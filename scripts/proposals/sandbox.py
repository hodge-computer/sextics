"""Compile untrusted Lean in an OS sandbox, then replay and audit read-only artifacts."""
import concurrent.futures
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import threading
import time
import tomllib
import uuid

from check import command, parse_header_imports, require, strip_comments, target_source, witness_source

SANDBOX_IMAGE = 'ubuntu:24.04'


def lean_options(lean_root):
    """The Lake package's Lean options, as flags for modules compiled outside Lake."""
    options = tomllib.loads((lean_root/'lakefile.toml').read_text()).get('leanOptions', {})
    return [f'-D{name}={str(value).lower() if isinstance(value, bool) else value}'
            for name, value in options.items()]


def _chmod_tree_writable(root_dir):
    root_dir.chmod(0o777)
    for subdir in root_dir.rglob('*'):
        if subdir.is_dir():
            subdir.chmod(0o777)


def _has_declarations(raw):
    decls = re.sub(r'^import\s+[^\n]+', '', strip_comments(raw.decode()), flags=re.M)
    return bool(decls.strip())


def _host_memory_mb():
    """Return total host RAM in MiB, or None if unavailable."""
    try:
        if platform.system() == 'Linux':
            for line in Path('/proc/meminfo').read_text().splitlines():
                if line.startswith('MemTotal:'):
                    return int(line.split()[1]) // 1024
        elif platform.system() == 'Darwin':
            out = subprocess.check_output(['sysctl', '-n', 'hw.memsize'], timeout=5)
            return int(out.decode().strip()) // (1024 * 1024)
    except Exception:
        return None
    return None


def _effective_limits(policy, *, host_memory_mb=None, host_cpus=None):
    """Clamp policy memory and CPU limits to the host runner's available resources."""
    mem_mb = int(policy['memoryMb'])
    if host_memory_mb is None:
        host_memory_mb = _host_memory_mb()
    if host_memory_mb is not None:
        mem_mb = min(mem_mb, max(4096, host_memory_mb - 1536))
    if host_cpus is None:
        host_cpus = os.cpu_count() or 2
    max_cpus = int(policy.get('maxCpus', 2))
    # Keep <= 20 GiB hosts (such as free 16 GB CI runners) at <= 2 workers so intra-file
    # parallelism does not exhaust memory; allow up to maxCpus on larger runners.
    cpus = min(2, host_cpus) if mem_mb <= 20480 else min(max_cpus, host_cpus)
    return mem_mb, max(1, cpus)


def _parallel_limits(policy, *, host_memory_mb=None, host_cpus=None):
    """Compute safe concurrent container limits for compilation and leanchecker replay."""
    mem_mb, cpus = _effective_limits(
        policy, host_memory_mb=host_memory_mb, host_cpus=host_cpus
    )
    if host_cpus is None:
        host_cpus = os.cpu_count() or 2
    # Keep <= 20 GiB hosts (such as free 16 GB CI runners) strictly sequential.
    if mem_mb <= 20480:
        return {
            'host_cpus': host_cpus,
            'single_mem_mb': mem_mb,
            'single_cpus': cpus,
            'compile_workers': 1,
            'compile_mem_mb': mem_mb,
            'compile_cpus': cpus,
            'checker_workers': 1,
            'checker_mem_mb': mem_mb,
            'checker_cpus': cpus,
        }
    compile_workers = max(1, min(int(policy.get('compileWorkers', 2)), max(1, host_cpus // 4)))
    compile_mem_mb = max(4096, mem_mb // compile_workers)
    compile_cpus = (
        cpus if compile_workers == 1
        else max(1, min(cpus, host_cpus // compile_workers))
    )
    checker_workers = max(1, min(int(policy.get('checkerWorkers', 4)), host_cpus))
    checker_mem_mb = max(4096, mem_mb // checker_workers)
    checker_cpus = max(1, min(cpus, max(1, host_cpus // checker_workers)))
    return {
        'host_cpus': host_cpus,
        'single_mem_mb': mem_mb,
        'single_cpus': cpus,
        'compile_workers': compile_workers,
        'compile_mem_mb': compile_mem_mb,
        'compile_cpus': compile_cpus,
        'checker_workers': checker_workers,
        'checker_mem_mb': checker_mem_mb,
        'checker_cpus': checker_cpus,
    }


def _oom_fallback_tiers(workers, *, single_mem_mb, single_cpus, host_cpus, make_fn):
    """Build progressively higher-RAM fallback tiers for OOM retries."""
    if workers <= 1:
        return []
    tiers = []
    mid_workers = max(2, min(4, workers // 3)) if workers >= 6 else (2 if workers >= 4 else 0)
    if mid_workers >= 2:
        mid_mem_mb = max(4096, single_mem_mb // mid_workers)
        mid_cpus = max(1, min(single_cpus, max(1, host_cpus // mid_workers)))
        tiers.append((mid_workers, make_fn(mid_mem_mb, mid_cpus, f'{mid_workers}-way')))
    tiers.append((1, make_fn(single_mem_mb, single_cpus, 'solo')))
    return tiers


def _library_deps(library_order, library_files):
    """Extract intra-library dependency edges among staged companion modules."""
    lib_set = set(library_order)
    deps = {}
    for mod in library_order:
        code = strip_comments(library_files[mod].decode())
        imports = {
            item
            for line in re.findall(r'^import\s+([^\n]+)', code, re.M)
            for item in line.split()
        }
        deps[mod] = sorted(imports & lib_set)
    return deps


def _is_oom_error(exc):
    """Detect memory-limit failures (Docker OOM exit 137 or Lean -M cap) eligible for solo retry."""
    msg = str(exc)
    return 'Command failed (137):' in msg or 'excessive memory consumption' in msg


def _dag_heights(order, dependents):
    """Longest downstream dependency path length from each node (0 for sinks)."""
    memo = {}
    def height(node):
        if node not in memo:
            children = dependents.get(node, ())
            memo[node] = 0 if not children else 1 + max(height(c) for c in children)
        return memo[node]
    for item in order:
        height(item)
    return memo


def _run_dag(order, deps_map, workers, fn, *, solo_fn=None, fallback_tiers=()):
    """Execute `fn(item)` respecting `deps_map` with up to `workers` concurrent calls.

    Ready nodes are prioritized by longest downstream critical-path length so long chains
    start as early as possible. When `workers > 1` and fallback tiers (or `solo_fn`) are
    provided, memory-limit failures are deferred while equal-or-higher-priority ready work
    continues, then retried once workers drain through progressively higher-RAM tiers.
    """
    if workers <= 1:
        for item in order:
            fn(item)
        return
    tiers = list(fallback_tiers)
    if solo_fn is not None and not tiers:
        tiers = [(1, solo_fn)]
    rank = {item: idx for idx, item in enumerate(order)}
    remaining_deps = {item: set(deps_map.get(item, ())) for item in order}
    dependents = {item: [] for item in order}
    for item, deps in remaining_deps.items():
        for dep in deps:
            dependents[dep].append(item)
    heights = _dag_heights(order, dependents)
    priority = lambda item: (-heights[item], rank[item])
    ready = sorted((item for item, deps in remaining_deps.items() if not deps), key=priority)
    oom_queue = []
    in_flight = {}
    first_error = None

    def mark_done(item):
        for child in dependents[item]:
            remaining_deps[child].discard(item)
            if not remaining_deps[child]:
                ready.append(child)
        ready.sort(key=priority)

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        while ((ready or oom_queue) and first_error is None) or in_flight:
            max_oom_height = max((heights[x] for x in oom_queue), default=-1)
            while ready and first_error is None and len(in_flight) < workers:
                if max_oom_height > 0 and heights[ready[0]] < max_oom_height:
                    break
                item = ready.pop(0)
                in_flight[pool.submit(fn, item)] = item
            if in_flight:
                done, _ = concurrent.futures.wait(
                    in_flight, return_when=concurrent.futures.FIRST_COMPLETED
                )
                for fut in done:
                    item = in_flight.pop(fut)
                    try:
                        fut.result()
                    except Exception as exc:
                        if tiers and first_error is None and _is_oom_error(exc):
                            oom_queue.append(item)
                        elif first_error is None:
                            first_error = exc
                    else:
                        mark_done(item)
            elif oom_queue and first_error is None:
                pending = sorted(oom_queue, key=priority)
                oom_queue.clear()
                for idx, (tier_workers, tier_fn) in enumerate(tiers):
                    if not pending or first_error is not None:
                        break
                    is_last = idx == len(tiers) - 1
                    # A single deferred item gains nothing from an intermediate multi-worker
                    # tier; promote it directly to the highest-RAM solo tier.
                    if len(pending) == 1 and not is_last:
                        continue
                    if tier_workers <= 1:
                        for retry_item in pending:
                            if first_error is not None:
                                break
                            try:
                                tier_fn(retry_item)
                            except Exception as exc:
                                first_error = exc
                                break
                            else:
                                mark_done(retry_item)
                        pending = []
                    else:
                        next_pending = []
                        with concurrent.futures.ThreadPoolExecutor(
                            max_workers=min(tier_workers, len(pending))
                        ) as tier_pool:
                            tier_futures = {}
                            queue = list(pending)
                            while (queue and first_error is None) or tier_futures:
                                while queue and first_error is None and len(tier_futures) < tier_workers:
                                    retry_item = queue.pop(0)
                                    tier_futures[tier_pool.submit(tier_fn, retry_item)] = retry_item
                                if not tier_futures:
                                    break
                                done, _ = concurrent.futures.wait(
                                    tier_futures, return_when=concurrent.futures.FIRST_COMPLETED
                                )
                                for fut in done:
                                    retry_item = tier_futures.pop(fut)
                                    try:
                                        fut.result()
                                    except Exception as exc:
                                        if not is_last and first_error is None and _is_oom_error(exc):
                                            next_pending.append(retry_item)
                                        elif first_error is None:
                                            first_error = exc
                                    else:
                                        mark_done(retry_item)
                        pending = sorted(next_pending, key=priority)
            else:
                break
    if first_error is not None:
        raise first_error


def checked_source(has_witness):
    target = 'HodgeWitness' if has_witness else 'HodgeTarget'
    source = (
        f'import {target}\nimport Proposal.Solution\n'
        'theorem HodgeSubmission.checked : HodgeComputer.HasCertificate '
        '(n := HodgeSubmission.n) HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A '
        ':= Submission.certificate\n'
    )
    if has_witness:
        source += (
            'theorem HodgeSubmission.checkedWitness : HodgeComputer.Verify '
            '(n := HodgeSubmission.n) HodgeSubmission.F HodgeSubmission.A HodgeSubmission.d HodgeSubmission.q '
            'HodgeWitness.D HodgeWitness.N HodgeWitness.Q := Submission.witness\n'
        )
    return source


def verify(root, files, instance, order, imports, policy, output, *,
           prepared=False, library_order=(), library_files=None):
    lean_root = root/'formal/lean'
    options = lean_options(lean_root)
    lake = shutil.which('lake')
    require(lake, 'Install the pinned Lean toolchain and Lake first')
    library_order = list(library_order)
    library_files = dict(library_files or {})
    if not prepared:
        preparation = [lake,'--no-cache','build','HodgeComputer.Verify',*imports]
        if platform.system() == 'Darwin':
            preparation = ['/usr/bin/sandbox-exec','-p','(version 1)(allow default)(deny network*)',*preparation]
        command(preparation,cwd=lean_root,timeout=policy['timeoutSeconds'])
    lean_path = command([lake,'env','printenv','LEAN_PATH'],cwd=lean_root).decode().strip()
    prefix = Path(command([lake,'env','lean','--print-prefix'],cwd=lean_root).decode().strip()).resolve()
    lean = prefix/'bin/lean'; checker = prefix/'bin/leanchecker'
    require(checker.is_file(), 'The pinned toolchain must include leanchecker')
    version = command([str(lean),'--version']).decode().strip()
    require('version 4.36.0,' in version, 'Wrong Lean version')
    system = platform.system()
    require(system in ('Darwin','Linux'), 'Supported verification hosts are macOS and Linux')
    if system == 'Darwin':
        require(Path('/usr/bin/sandbox-exec').is_file(), 'OS sandbox unavailable; refusing unisolated verification')
    else:
        require(shutil.which('docker'), 'Docker is required on Linux; refusing unisolated verification')
        require(os.getuid() != 0, 'Run the verifier as a non-root user')
        if subprocess.run(['docker', 'image', 'inspect', SANDBOX_IMAGE],
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode != 0:
            command(['docker', 'pull', SANDBOX_IMAGE], timeout=180)
    deadline = time.monotonic()+policy['timeoutSeconds']
    limits = _parallel_limits(policy)
    single_mem_mb = limits['single_mem_mb']
    single_cpus = limits['single_cpus']
    print_lock = threading.Lock()
    with tempfile.TemporaryDirectory(prefix='hodge-proof-') as temp:
        tmp = Path(temp).resolve(); tmp.chmod(0o755)
        sources = tmp/'source'; artifacts = tmp/'artifacts'; protected = tmp/'protected'; checked = tmp/'checked'
        stage_root = tmp/'stage'
        (sources/'Proposal').mkdir(parents=True)
        (artifacts/'Proposal').mkdir(parents=True)
        stage_root.mkdir()
        for directory in (protected,checked):
            directory.mkdir()
            directory.chmod(0o777)
        lib_src = None; lib_overlay = None
        if library_order:
            lib_src = tmp/'lib_source'; lib_overlay = tmp/'lib_overlay'
            lib_src.mkdir(); lib_overlay.mkdir()
            # Populate a read-only HodgeComputer overlay with all trusted base .olean* files
            # outside library_order so Lean 4's package-root LEAN_PATH lookup finds both
            # base HodgeComputer.* modules and freshly compiled companion modules without
            # ever exposing base .olean files to a writable sandbox directory.
            excluded_stems = {Path(*mod.split('.')).as_posix() for mod in library_order}
            base_lib_dir = lean_root / '.lake/build/lib/lean'
            for item in (base_lib_dir / 'HodgeComputer',):
                if item.is_dir():
                    for src_file in item.rglob('*'):
                        if not src_file.is_file(): continue
                        rel_posix = src_file.relative_to(base_lib_dir).as_posix()
                        if not (rel_posix.endswith('.olean') or rel_posix.endswith('.olean.private') or rel_posix.endswith('.olean.server')):
                            continue
                        stem = rel_posix.split('.olean', 1)[0]
                        if stem in excluded_stems:
                            continue
                        dst_file = lib_overlay / rel_posix
                        dst_file.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(src_file, dst_file)
            for top_file in base_lib_dir.glob('HodgeComputer.olean*'):
                if top_file.is_file():
                    shutil.copy2(top_file, lib_overlay / top_file.name)
            for mod in library_order:
                rel = Path(*mod.split('.')).with_suffix('.lean')
                src_path = lib_src / rel
                src_path.parent.mkdir(parents=True, exist_ok=True)
                src_path.write_bytes(library_files[mod])
                (lib_overlay / rel.parent).mkdir(parents=True, exist_ok=True)
        for name, raw in files.items():
            if name.endswith('.lean'): (sources/'Proposal'/name).write_bytes(raw)
        (sources/'HodgeTarget.lean').write_text(target_source(instance))
        has_witness = 'witness.json' in files
        if has_witness:
            (sources/'HodgeWitness.lean').write_text(witness_source(files['witness.json']))
        (sources/'HodgeChecked.lean').write_text(checked_source(has_witness))
        # Protected and checked artifacts come first so candidate library or proposal outputs
        # can never shadow HodgeTarget, HodgeWitness, or HodgeChecked. The read-only
        # lib_overlay precedes lean_path so companion Constructions modules override base builds.
        search_entries = [str(protected), str(checked)]
        if lib_overlay is not None:
            search_entries.append(str(lib_overlay))
        search_entries.extend([lean_path, str(artifacts)])
        env = {'PATH':str(prefix/'bin')+':/usr/bin:/bin','HOME':'/nonexistent','LEAN_SYSROOT':str(prefix),
               'LEAN_PATH':':'.join(search_entries),'LANG':'en_US.UTF-8'}
        mounted_dirs = [root,prefix,sources,artifacts,protected,checked]
        if lib_src is not None:
            mounted_dirs.extend([lib_src, lib_overlay])
        def run(args, label, writable=None, workdir=None, *, mem_mb=None, cpus=None, extra_mounts=()):
            cwd = workdir or sources
            run_mem_mb = single_mem_mb if mem_mb is None else mem_mb
            run_cpus = single_cpus if cpus is None else cpus
            mounts = list(mounted_dirs)
            for extra in extra_mounts:
                if extra not in mounts:
                    mounts.append(extra)
            remaining = int(deadline-time.monotonic())
            require(remaining > 0, 'Verification time budget exhausted')
            if system == 'Darwin':
                quote = json.dumps
                reads = [*mounts,Path('/System'),Path('/usr/lib'),Path('/usr/share'),Path('/Library/Apple/System'),Path('/dev/null'),Path('/dev/urandom')]
                profile = '(version 1)\n(deny default)\n(allow process-exec sysctl-read mach-lookup file-read-metadata)\n'
                profile += '(allow file-read* (literal "/") '+ ' '.join('(subpath '+quote(str(p))+')' for p in reads)+')\n'
                profile += '(allow file-write* (literal "/dev/null")'+(' (subpath '+quote(str(writable))+')' if writable else '')+')\n'
                command_line = ['/usr/bin/sandbox-exec','-p',profile,*args]
            else:
                container_name = 'hodge-proof-'+uuid.uuid4().hex
                command_line = ['docker','run','--rm','--name',container_name,'--network','none','--read-only','--cap-drop','ALL',
                    '--security-opt','no-new-privileges','--pids-limit','256','--memory',f'{run_mem_mb}m',
                    '--cpus',str(run_cpus),'--user',f'{os.getuid()}:{os.getgid()}',
                    '--tmpfs','/tmp:rw,noexec,nosuid,size=64m']
                for p in mounts:
                    mode = 'rw' if p == writable else 'ro'
                    command_line += ['-v',f'{p}:{p}:{mode}']
                for k,v in env.items(): command_line += ['-e',f'{k}={v}']
                command_line += ['-w',str(cwd),SANDBOX_IMAGE,*args]
            started = time.monotonic()
            with print_lock:
                print(f'{label}: starting', flush=True)
            try:
                with (output/f'{label}.log').open('wb') as log:
                    command(command_line,cwd=cwd,env=env,timeout=remaining,stdout=log)
            except ValueError as error:
                with print_lock:
                    print(f'{label}: failed after {time.monotonic()-started:.1f}s', flush=True)
                raise ValueError(f'{label} failed; see {label}.log in the verification artifact: {error}') from error
            else:
                with print_lock:
                    print(f'{label}: passed in {time.monotonic()-started:.1f}s', flush=True)
            finally:
                if system == 'Linux':
                    subprocess.run(['docker','rm','--force',container_name],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,timeout=30)
        def check_outputs(directory, rel_names):
            allowed = {f'{name.removesuffix(".lean")}{suffix}' for name in rel_names
                       for suffix in ('.olean','.olean.private','.olean.server')}
            for file in directory.rglob('*'):
                require(not file.is_symlink(), 'Symlink compiler artifact')
                if file.is_dir(): continue
                require(file.is_file() and file.relative_to(directory).as_posix() in allowed,
                        'Unexpected compiler artifact')
        protected_names = ['HodgeTarget.lean'] + (['HodgeWitness.lean'] if has_witness else [])
        for file in protected_names:
            run([str(lean),'-j',str(single_cpus),'-M',str(single_mem_mb),*options,
                 '-o',str(protected/file.replace('.lean','.olean')),
                 file], 'compile-'+file.removesuffix('.lean'),protected)
        check_outputs(protected, protected_names)
        if library_order:
            library_deps = _library_deps(library_order, library_files)
            lib_workers = 1 if len(library_order) <= 1 else limits['compile_workers']
            lib_mem_mb = single_mem_mb if lib_workers == 1 else limits['compile_mem_mb']
            lib_cpus = single_cpus if lib_workers == 1 else limits['compile_cpus']
            def compile_library(mod, *, mem_mb=lib_mem_mb, cpus=lib_cpus, retry_tag=''):
                rel = Path(*mod.split('.')).with_suffix('.lean')
                rel_posix = rel.as_posix()
                if retry_tag:
                    with print_lock:
                        print(f'compile-lib-{mod}: retrying ({retry_tag}) with {mem_mb} MiB', flush=True)
                stage = stage_root / f'lib-{mod}-{uuid.uuid4().hex[:8]}'
                (stage / rel.parent).mkdir(parents=True, exist_ok=True)
                _chmod_tree_writable(stage)
                try:
                    run([str(lean),'-j',str(cpus),'-M',str(mem_mb),*options,
                         '-o',str(stage/rel_posix.replace('.lean','.olean')),
                         rel_posix], 'compile-lib-'+mod, writable=stage, workdir=lib_src,
                        mem_mb=mem_mb, cpus=cpus, extra_mounts=(stage,))
                    check_outputs(stage, [rel_posix])
                    for produced in list(stage.rglob('*')):
                        if produced.is_file():
                            rel_out = produced.relative_to(stage)
                            shutil.move(str(produced), str(lib_overlay / rel_out))
                finally:
                    shutil.rmtree(stage, ignore_errors=True)
            _run_dag(
                library_order,
                library_deps,
                lib_workers,
                compile_library,
                fallback_tiers=_oom_fallback_tiers(
                    lib_workers,
                    single_mem_mb=single_mem_mb,
                    single_cpus=single_cpus,
                    host_cpus=limits['host_cpus'],
                    make_fn=lambda m, c, tag: (
                        lambda mod, m=m, c=c, tag=tag: compile_library(mod, mem_mb=m, cpus=c, retry_tag=tag)
                    ),
                ),
            )
        proposal_deps = {
            file: parse_header_imports(file, files[file], allow_proposal=True)[0]
            for file in order
        }
        compile_workers = 1 if len(order) <= 1 else limits['compile_workers']
        compile_mem_mb = single_mem_mb if compile_workers == 1 else limits['compile_mem_mb']
        compile_cpus = single_cpus if compile_workers == 1 else limits['compile_cpus']
        def compile_proposal(file, *, mem_mb=compile_mem_mb, cpus=compile_cpus, retry_tag=''):
            stem = file.removesuffix('.lean')
            relative = 'Proposal/'+file
            if retry_tag:
                with print_lock:
                    print(f'compile-{stem}: retrying ({retry_tag}) with {mem_mb} MiB', flush=True)
            stage = stage_root / f'{stem}-{uuid.uuid4().hex[:8]}'
            (stage / 'Proposal').mkdir(parents=True)
            _chmod_tree_writable(stage)
            try:
                run([str(lean),'-j',str(cpus),'-M',str(mem_mb),*options,
                     '-o',str(stage/relative.replace('.lean','.olean')),
                     relative], 'compile-'+stem, writable=stage,
                    mem_mb=mem_mb, cpus=cpus, extra_mounts=(stage,))
                check_outputs(stage, [relative])
                for produced in list((stage / 'Proposal').iterdir()):
                    if produced.is_file():
                        shutil.move(str(produced), str(artifacts / 'Proposal' / produced.name))
            finally:
                shutil.rmtree(stage, ignore_errors=True)
        _run_dag(
            order,
            proposal_deps,
            compile_workers,
            compile_proposal,
            fallback_tiers=_oom_fallback_tiers(
                compile_workers,
                single_mem_mb=single_mem_mb,
                single_cpus=single_cpus,
                host_cpus=limits['host_cpus'],
                make_fn=lambda m, c, tag: (
                    lambda file, m=m, c=c, tag=tag: compile_proposal(file, mem_mb=m, cpus=c, retry_tag=tag)
                ),
            ),
        )
        check_outputs(artifacts, ['Proposal/'+f for f in order])
        run([str(lean),'-j',str(single_cpus),'-M',str(single_mem_mb),*options,
             '-o',str(checked/'HodgeChecked.olean'),
             'HodgeChecked.lean'], 'compile-HodgeChecked',checked)
        check_outputs(checked, ['HodgeChecked.lean'])
        # leanchecker starts one concurrent task per matching module. A namespace
        # replay can exhaust memory on large submissions even with Docker CPU limits.
        # Use a fresh, read-only process for every module, including unused helpers.
        replay_tasks = [
            (mod, 'kernel-lib-'+mod)
            for mod in library_order
            if _has_declarations(library_files[mod])
        ]
        sequence = [*protected_names,*order,'HodgeChecked.lean']
        for file in sequence:
            stem = file.removesuffix('.lean')
            module = stem if file in protected_names or file == 'HodgeChecked.lean' else 'Proposal.'+stem
            replay_tasks.append((module, 'kernel-'+stem))
        checker_workers = 1 if len(replay_tasks) <= 1 else limits['checker_workers']
        checker_mem_mb = single_mem_mb if checker_workers == 1 else limits['checker_mem_mb']
        checker_cpus = single_cpus if checker_workers == 1 else limits['checker_cpus']
        def replay_module(task, *, mem_mb=checker_mem_mb, cpus=checker_cpus, retry_tag=''):
            if retry_tag:
                with print_lock:
                    print(f'{task[1]}: retrying ({retry_tag}) with {mem_mb} MiB', flush=True)
            run(
                [str(checker),'--verbose',task[0]],
                task[1],
                mem_mb=mem_mb,
                cpus=cpus,
            )
        _run_dag(
            replay_tasks,
            {},
            checker_workers,
            replay_module,
            fallback_tiers=_oom_fallback_tiers(
                checker_workers,
                single_mem_mb=single_mem_mb,
                single_cpus=single_cpus,
                host_cpus=limits['host_cpus'],
                make_fn=lambda m, c, tag: (
                    lambda task, m=m, c=c, tag=tag: replay_module(task, mem_mb=m, cpus=c, retry_tag=tag)
                ),
            ),
        )
        run([str(lean),'--run',str(root/'scripts/proposals/Audit.lean'),*(['witness'] if has_witness else [])], 'theorem-audit')
        audit = json.loads((output/'theorem-audit.log').read_text())
        require(audit['theorem']=='HodgeSubmission.checked', 'Missing trusted theorem audit')
        require(audit['witnessChecked'] == has_witness, 'Missing witness binding audit')
        result = {'leanVersion':version,'kernelReplay':True,'axioms':audit['axioms'],'witnessChecked':has_witness,
                  'theorem':'Submission.certificate','sandbox':'sandbox-exec' if system=='Darwin' else 'docker-no-network',
                  'toolchain':(lean_root/'lean-toolchain').read_text().strip()}
        if library_order:
            result['libraryModules'] = library_order
        return result
