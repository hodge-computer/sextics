#!/usr/bin/env python3
"""Regression checks for new-solve routing and maintenance verification scope."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proposals"))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


library = load("check_library", ROOT / "scripts/check-library.py")
classifier = load("classify", ROOT / "scripts/proposals/classify.py")
checker = load("proposal_check", ROOT / "scripts/proposals/check.py")
sandbox = load("proposal_sandbox", ROOT / "scripts/proposals/sandbox.py")


class MaintenanceChecks(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.write("formal/lean/HodgeComputer/Verify.lean", "")
        self.write("formal/lean/HodgeComputer/Helper.lean", "import HodgeComputer.Verify\n")
        for instance in ("first", "second"):
            self.write(f"data/{instance}/acceptance.json", "{}")
            self.write(f"data/{instance}/Solution.lean", "import HodgeTarget\n")

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def plan(self, *changes):
        return library.verification_plan(self.root, changes)

    def test_shared_contract_rechecks_all_existing_solves(self):
        plan = self.plan("formal/lean/HodgeComputer/Verify.lean")
        self.assertEqual(plan["instances"], ["first", "second"])
        self.assertEqual(plan["modules"], ["HodgeComputer.Helper", "HodgeComputer.Verify"])

    def test_source_target_and_witness_edits_recheck_the_instance(self):
        for name in ("Solution.lean", "Helper.lean", "instance.rec", "witness.json"):
            with self.subTest(name=name):
                self.assertEqual(self.plan("data/first/" + name)["instances"], ["first"])

    def test_prose_presentation_and_attribution_edits_do_not_require_lean(self):
        names = ("solution.md", "acceptance.json", "presentation.json", "slice.json", "note.md", "divisor.json")
        self.assertEqual(self.plan(*(f"data/first/{name}" for name in names)),
                         {"modules": [], "instances": []})

    def test_documentation_inside_the_library_requires_no_lean(self):
        self.assertEqual(self.plan("formal/lean/HodgeComputer/README.md"),
                         {"modules": [], "instances": []})

    def test_other_files_inside_the_library_recheck_everything(self):
        plan = self.plan("formal/lean/lakefile.toml")
        self.assertEqual(plan["instances"], ["first", "second"])
        self.assertEqual(plan["modules"], ["HodgeComputer.Helper", "HodgeComputer.Verify"])

    def test_verifier_edit_rechecks_existing_solves(self):
        self.assertEqual(self.plan("scripts/proposals/Audit.lean")["instances"], ["first", "second"])

    def test_policy_only_edit_does_not_recheck_existing_solves(self):
        self.assertEqual(self.plan(".github/solve-policy.json"), {"modules": [], "instances": []})

    def test_shared_build_includes_dependencies_of_affected_instances(self):
        self.write("data/first/Solution.lean", "import HodgeTarget\nimport HodgeComputer.Helper\n")
        self.assertEqual(library.required_modules(self.root, ["first"], []),
                         ["HodgeComputer.Helper", "HodgeComputer.Verify"])

    def test_each_live_accepted_instance_has_its_own_job(self):
        accepted = sorted(p.parent.name for p in (ROOT / "data").glob("*/acceptance.json"))
        policy = json.loads((ROOT / ".github/solve-policy.json").read_text())
        jobs = library.verification_jobs(
            {"modules": ["HodgeComputer.Verify"], "instances": accepted},
            policy,
        )
        self.assertEqual(len(jobs), len(accepted) + 1)
        self.assertEqual([job["instance"] for job in jobs if job["phase"] == "applications"], accepted)
        self.assertEqual(library.verification_jobs({"modules": [], "instances": []}), [])

    def test_large_runner_routing_and_host_clamping(self):
        policy = {
            "memoryMb": 57344,
            "maxCpus": 8,
            "largeRunner": "ubuntu-24.04-16core-64gb",
            "largeRunnerInstances": ["heavy"],
        }
        jobs = library.verification_jobs(
            {"modules": ["HodgeComputer.Verify"], "instances": ["light", "heavy"]},
            policy,
        )
        runners = {(j["phase"], j["instance"]): j["runner"] for j in jobs}
        self.assertEqual(runners[("shared", "")], "ubuntu-24.04")
        self.assertEqual(runners[("applications", "light")], "ubuntu-24.04")
        self.assertEqual(runners[("applications", "heavy")], "ubuntu-24.04-16core-64gb")
        self.assertEqual(sandbox._effective_limits(policy, host_memory_mb=65536, host_cpus=16), (57344, 8))
        self.assertEqual(sandbox._effective_limits(policy, host_memory_mb=16000, host_cpus=4), (14464, 2))
        self.assertEqual(sandbox._effective_limits(policy, host_memory_mb=32768, host_cpus=4), (31232, 4))

    def test_parallel_limits_and_dag_scheduler(self):
        import threading
        policy = {
            "memoryMb": 57344,
            "maxCpus": 8,
            "compileWorkers": 2,
            "checkerWorkers": 4,
        }
        # Free 16 GB / 4-core runner stays strictly sequential.
        small = sandbox._parallel_limits(policy, host_memory_mb=16000, host_cpus=4)
        self.assertEqual(small["compile_workers"], 1)
        self.assertEqual(small["checker_workers"], 1)
        self.assertEqual(small["compile_cpus"], 2)
        self.assertEqual(small["compile_mem_mb"], 14464)

        # 64 GB / 16-core runner enables 2-way DAG compile and 4-way leanchecker within 56 GiB.
        large = sandbox._parallel_limits(policy, host_memory_mb=65536, host_cpus=16)
        self.assertEqual(large["single_mem_mb"], 57344)
        self.assertEqual(large["single_cpus"], 8)
        self.assertEqual(large["compile_workers"], 2)
        self.assertEqual(large["compile_mem_mb"], 28672)
        self.assertEqual(large["compile_cpus"], 8)
        self.assertEqual(large["checker_workers"], 4)
        self.assertEqual(large["checker_mem_mb"], 14336)
        self.assertEqual(large["checker_cpus"], 4)
        self.assertLessEqual(large["compile_workers"] * large["compile_mem_mb"], large["single_mem_mb"])
        self.assertLessEqual(large["checker_workers"] * large["checker_mem_mb"], large["single_mem_mb"])

        # r7i.4xlarge (128 GiB / 16 vCPU) policy sizing and 2-tier OOM fallbacks.
        aws_policy = {
            "memoryMb": 120832,
            "maxCpus": 16,
            "compileWorkers": 4,
            "checkerWorkers": 12,
        }
        aws = sandbox._parallel_limits(aws_policy, host_memory_mb=126976, host_cpus=16)
        self.assertEqual(aws["single_mem_mb"], 120832)
        self.assertEqual(aws["compile_workers"], 4)
        self.assertEqual(aws["compile_mem_mb"], 30208)
        self.assertEqual(aws["compile_cpus"], 4)
        self.assertEqual(aws["checker_workers"], 12)
        self.assertEqual(aws["checker_mem_mb"], 10069)
        self.assertEqual(aws["checker_cpus"], 1)
        checker_tiers = sandbox._oom_fallback_tiers(
            aws["checker_workers"],
            single_mem_mb=aws["single_mem_mb"],
            single_cpus=aws["single_cpus"],
            host_cpus=aws["host_cpus"],
            make_fn=lambda m, c, tag: (m, c, tag),
        )
        self.assertEqual(checker_tiers, [(4, (30208, 4, "4-way")), (1, (120832, 16, "solo"))])
        compile_tiers = sandbox._oom_fallback_tiers(
            aws["compile_workers"],
            single_mem_mb=aws["single_mem_mb"],
            single_cpus=aws["single_cpus"],
            host_cpus=aws["host_cpus"],
            make_fn=lambda m, c, tag: (m, c, tag),
        )
        self.assertEqual(compile_tiers, [(2, (60416, 8, "2-way")), (1, (120832, 16, "solo"))])

        # DAG scheduler respects dependencies and runs independent branches concurrently.
        order = ["A", "B", "C", "D"]
        deps = {"A": [], "B": [], "C": ["A", "B"], "D": ["C"]}
        barrier = threading.Barrier(2, timeout=2.0)
        finished = []
        lock = threading.Lock()

        def run_node(node):
            if node in ("A", "B"):
                barrier.wait()
            with lock:
                for dep in deps[node]:
                    self.assertIn(dep, finished)
                finished.append(node)

        sandbox._run_dag(order, deps, 2, run_node)
        self.assertEqual(set(finished), set(order))
        self.assertLess(finished.index("A"), finished.index("C"))
        self.assertLess(finished.index("B"), finished.index("C"))
        self.assertLess(finished.index("C"), finished.index("D"))

        # Sequential mode runs in exact order.
        seq = []
        sandbox._run_dag(order, deps, 1, seq.append)
        self.assertEqual(seq, order)

        # Failures prevent downstream nodes from starting.
        started = []

        def fail_on_a(node):
            with lock:
                started.append(node)
            if node == "A":
                raise RuntimeError("boom")

        with self.assertRaisesRegex(RuntimeError, "boom"):
            sandbox._run_dag(order, deps, 2, fail_on_a)
        self.assertNotIn("C", started)
        self.assertNotIn("D", started)

    def test_library_deps_extracts_intra_library_edges_ignoring_comments(self):
        order = [
            "HodgeComputer.Constructions.Pkg.A",
            "HodgeComputer.Constructions.Pkg.B",
            "HodgeComputer.Constructions.Pkg.C",
        ]
        files = {
            order[0]: b"import HodgeComputer.Verify\n-- import HodgeComputer.Constructions.Pkg.C\ndef a : Nat := 1\n",
            order[1]: b"/- import HodgeComputer.Constructions.Pkg.A -/\nimport Mathlib.Data.Nat.Basic\ndef b : Nat := 2\n",
            order[2]: (
                b"import HodgeComputer.Constructions.Pkg.A HodgeComputer.Constructions.Pkg.B\n"
                b"import HodgeComputer.Verify\n"
                b"def c : Nat := a + b\n"
            ),
        }
        self.assertEqual(
            sandbox._library_deps(order, files),
            {
                order[0]: [],
                order[1]: [],
                order[2]: [order[0], order[1]],
            },
        )

    def test_run_dag_retries_oom_items_solo_after_draining_workers(self):
        import threading
        import time
        self.assertTrue(sandbox._is_oom_error(ValueError("x failed: Command failed (137): docker")))
        self.assertTrue(sandbox._is_oom_error(ValueError("error: (kernel) excessive memory consumption detected")))
        self.assertFalse(sandbox._is_oom_error(ValueError("x failed: Command failed (1): docker\ntype mismatch")))

        order = ["A", "B", "C"]
        deps = {"A": [], "B": [], "C": ["A", "B"]}
        active = 0
        max_active_during_solo = 0
        solo_ran = []
        done = []
        lock = threading.Lock()

        def run_parallel(node):
            nonlocal active
            with lock:
                active += 1
            try:
                if node == "A":
                    raise ValueError("compile-A failed: error: (kernel) excessive memory consumption detected")
                if node == "B":
                    time.sleep(0.05)
                with lock:
                    done.append(node)
            finally:
                with lock:
                    active -= 1

        def run_solo(node):
            nonlocal max_active_during_solo
            with lock:
                max_active_during_solo = max(max_active_during_solo, active)
                solo_ran.append(node)
                done.append(node)

        sandbox._run_dag(order, deps, 2, run_parallel, solo_fn=run_solo)
        self.assertEqual(solo_ran, ["A"])
        self.assertEqual(max_active_during_solo, 0)
        self.assertEqual(set(done), {"A", "B", "C"})
        self.assertLess(done.index("B"), done.index("A"))
        self.assertLess(done.index("A"), done.index("C"))

        # A failing solo retry aborts downstream nodes.
        started = []

        def run_parallel_2(node):
            with lock:
                started.append(node)
            if node == "A":
                raise ValueError("kernel-A failed: Command failed (137): docker")

        def fail_solo(node):
            raise ValueError("still OOM at 56 GiB")

        with self.assertRaisesRegex(ValueError, "still OOM at 56 GiB"):
            sandbox._run_dag(order, deps, 2, run_parallel_2, solo_fn=fail_solo)
        self.assertNotIn("C", started)

    def test_run_dag_critical_path_ordering_and_deferred_two_tier_fallback(self):
        import threading
        # Critical-path-first: long chain (L0 -> L1 -> L2) is dispatched ahead of earlier-ranked leaf S2.
        order = ["S1", "S2", "L0", "L1", "L2"]
        deps = {"S1": [], "S2": [], "L0": [], "L1": ["L0"], "L2": ["L1"]}
        started = []
        lock = threading.Lock()
        barrier = threading.Barrier(2, timeout=2.0)

        def record_start(node):
            with lock:
                started.append(node)
            # Record both starts before either worker can pick up another task.
            if node in ("L0", "S1"):
                barrier.wait()

        sandbox._run_dag(order, deps, 2, record_start)
        self.assertEqual(set(started[:2]), {"L0", "S1"})
        self.assertEqual(set(started), set(order))

        # Deferred 2-tier fallback on independent tasks: Tier 1 finishes all items before a
        # single drain into Tier 2; Tier-2 OOM promotes to Tier 3 solo.
        tasks = ["T1", "T2", "T3", "T4"]
        tier1_seen = []
        tier2_seen = []
        solo_seen = []
        tier1_active = 0
        tier2_max_tier1_active = 0

        def tier1(node):
            nonlocal tier1_active
            with lock:
                tier1_active += 1
                tier1_seen.append(node)
            try:
                if node in ("T1", "T2"):
                    raise ValueError(f"{node} failed: Command failed (137): docker")
            finally:
                with lock:
                    tier1_active -= 1

        def tier2(node):
            nonlocal tier2_max_tier1_active
            with lock:
                tier2_max_tier1_active = max(tier2_max_tier1_active, tier1_active)
                tier2_seen.append(node)
            if node == "T2":
                raise ValueError(f"{node} failed: excessive memory consumption")

        def tier3(node):
            with lock:
                solo_seen.append(node)

        sandbox._run_dag(tasks, {}, 4, tier1, fallback_tiers=[(2, tier2), (1, tier3)])
        self.assertEqual(set(tier1_seen), set(tasks))
        self.assertEqual(tier2_max_tier1_active, 0)
        self.assertEqual(set(tier2_seen), {"T1", "T2"})
        self.assertEqual(solo_seen, ["T2"])

        # A single OOM item skips intermediate Tier 2 and goes directly to solo Tier 3.
        t2_single = []
        t3_single = []
        sandbox._run_dag(
            ["X", "Y"],
            {},
            2,
            lambda n: (_ for _ in ()).throw(ValueError("Command failed (137): docker")) if n == "X" else None,
            fallback_tiers=[(2, t2_single.append), (1, t3_single.append)],
        )
        self.assertEqual(t2_single, [])
        self.assertEqual(t3_single, ["X"])

    def test_import_only_umbrellas_do_not_replay_entire_subtrees(self):
        self.write("formal/lean/HodgeComputer/Verify.lean", "def example : Nat := 0\n")
        self.write("formal/lean/HodgeComputer.lean", "/- umbrella -/\nimport HodgeComputer.Verify\n")
        self.assertEqual(library.replay_modules(self.root,
            ["HodgeComputer", "HodgeComputer.Helper", "HodgeComputer.Verify"]),
            ["HodgeComputer.Verify"])

    def test_candidate_receipt_does_not_turn_a_new_solve_into_maintenance(self):
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=self.root, stderr=subprocess.DEVNULL).decode().strip()
        git("init", "-q")
        git("config", "user.name", "CI fixture")
        git("config", "user.email", "ci@example.invalid")
        git("add", ".")
        git("commit", "-qm", "Base")
        base = git("rev-parse", "HEAD")
        self.write("data/first/Solution.lean", "import HodgeTarget\n-- maintained\n")
        git("add", ".")
        git("commit", "-qm", "Existing solve maintenance")
        previous = classifier.ROOT
        classifier.ROOT = self.root
        self.addCleanup(setattr, classifier, "ROOT", previous)
        self.assertEqual(classifier.classify(base, git("rev-parse", "HEAD")), "maintenance")
        self.write("data/new/acceptance.json", "{}")
        self.write("data/new/Solution.lean", "import HodgeTarget\n")
        git("add", ".")
        git("commit", "-qm", "New solve with a candidate receipt")
        self.assertEqual(classifier.classify(base, git("rev-parse", "HEAD")), "solve")


class CombinedSolveProposalChecks(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.policy = {"mode": "live", "maxFiles": 996, "timeoutSeconds": 60, "memoryMb": 4096}
        self.write("formal/lean/HodgeComputer/Verify.lean", "def verifyMarker : Nat := 0\n")
        self.write("formal/lean/HodgeComputer/Constructions/Base.lean", "import HodgeComputer.Verify\ndef baseMarker : Nat := 1\n")
        self.write("formal/lean/HodgeComputer/Constructions/Dependent.lean", "import HodgeComputer.Constructions.Base\ndef depMarker : Nat := 2\n")
        self.write("formal/TECHNIQUES.md", "# Techniques\n")
        self.write("docs/01-certificates.md", "# Chapter 1\n")
        self.write("docs/overview.md", "# Overview\n")
        self.write("docs/index.json", json.dumps({
            "overview": {"source": "docs/overview.md", "content": "docs/overview.html"},
            "pages": [{"id": "certificates", "source": "docs/01-certificates.md", "content": "docs/certificates.html"}],
        }))
        self.write("data/open/instance.rec", "id: open\nq: 1\nF: X0**6\nA: Y0**6\n")
        self.write("data/first/instance.rec", "id: first\nq: 1\nF: X0**6\nA: Y0**6\n")
        self.write("data/first/Solution.lean", "import HodgeTarget\n")
        self.write("data/first/acceptance.json", "{}")
        self.git("init", "-q")
        self.git("config", "user.name", "CI fixture")
        self.git("config", "user.email", "ci@example.invalid")
        self.git("add", ".")
        self.git("commit", "-qm", "Base")
        self.base = self.git("rev-parse", "HEAD")
        self.prev_check_root = checker.ROOT
        self.prev_class_root = classifier.ROOT
        checker.ROOT = self.root
        classifier.ROOT = self.root
        self.addCleanup(setattr, checker, "ROOT", self.prev_check_root)
        self.addCleanup(setattr, classifier, "ROOT", self.prev_class_root)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, stderr=subprocess.DEVNULL).decode().strip()

    def add_minimal_solve(self, solution_body="import HodgeTarget\n"):
        self.write("data/open/solution.md", "# Open proof\n\nDetails.\n")
        self.write("data/open/Solution.lean", solution_body)

    def commit_branch(self, name):
        self.git("checkout", "-q", "-B", name, self.base)

    def test_solve_uses_directory_and_checks_any_exported_witness(self):
        for export in (False, True):
            with self.subTest(export=export):
                self.commit_branch(f"solve-{export}")
                self.add_minimal_solve()
                if export:
                    self.write("data/open/witness.json", json.dumps({"D": "1", "N": ["0"] * 6, "Q": "0"}))
                self.git("add", ".")
                self.git("commit", "-qm", "Propose solution")
                head = self.git("rev-parse", "HEAD")
                self.assertEqual(classifier.classify(self.base, head), "solve")
                rid, files, target, _ = checker.read_proposal(self.base, head, "alice", self.policy)
                self.assertEqual(rid, target["id"])
                self.assertEqual("witness.json" in files, export)
                wrapper = sandbox.checked_source("witness.json" in files)
                self.assertIn(":= Submission.certificate", wrapper)
                self.assertEqual(":= Submission.witness" in wrapper, export)
                self.assertEqual("HodgeWitness.D HodgeWitness.N HodgeWitness.Q" in wrapper, export)

    def test_incomplete_solve_or_malformed_witness_is_rejected(self):
        for name in ("Solution.lean", "solution.md", "witness.json"):
            with self.subTest(name=name):
                self.commit_branch("invalid-" + name)
                self.add_minimal_solve()
                if name == "witness.json":
                    self.write("data/open/witness.json", "{}")
                else:
                    (self.root / "data/open" / name).unlink()
                self.git("add", ".")
                self.git("commit", "-qm", "Incomplete solution")
                head = self.git("rev-parse", "HEAD")
                self.assertEqual(classifier.classify(self.base, head), "solve")
                with self.assertRaises(ValueError):
                    checker.read_proposal(self.base, head, "alice", self.policy)

    def test_combined_solve_with_library_and_book_companions_accepted(self):
        self.commit_branch("combined-ok")
        self.add_minimal_solve(
            "import HodgeTarget\nimport HodgeComputer.Constructions.NewPkg.Helper\n"
        )
        self.write("formal/lean/HodgeComputer/Constructions/NewPkg/Helper.lean",
                   "import HodgeComputer.Constructions.Base\ndef helperVal : Nat := 3\n")
        self.write("formal/lean/HodgeComputer/Constructions/NewPkg/README.md", "# NewPkg\n")
        self.write("formal/TECHNIQUES.md", "# Techniques\n\nAdded NewPkg.\n")
        self.write("docs/01-certificates.md", "# Chapter 1\n\n## New section\n")
        self.git("add", ".")
        self.git("commit", "-qm", "Combined solve PR")
        head = self.git("rev-parse", "HEAD")
        self.assertEqual(classifier.classify(self.base, head), "solve")
        rid, files, instance, companions = checker.read_proposal(self.base, head, "alice", self.policy)
        self.assertEqual(rid, "open")
        self.assertEqual(instance["id"], rid)
        self.assertEqual(set(files), {"solution.md", "Solution.lean"})
        self.assertEqual(set(companions), {
            "formal/lean/HodgeComputer/Constructions/NewPkg/Helper.lean",
            "formal/lean/HodgeComputer/Constructions/NewPkg/README.md",
            "formal/TECHNIQUES.md",
            "docs/01-certificates.md",
        })
        lib_files = {
            checker.library_module_name(p): raw
            for p, raw in companions.items()
            if checker.companion_kind(p) == "library"
        }
        lib_order, lib_imports, staged = checker.library_module_order(self.root, lib_files)
        self.assertEqual(lib_order, ["HodgeComputer.Constructions.NewPkg.Helper"])
        self.assertEqual(lib_imports, ["HodgeComputer.Constructions.Base"])
        self.assertEqual(set(staged), {"HodgeComputer.Constructions.NewPkg.Helper"})

    def test_combined_solve_rejects_protected_paths(self):
        forbidden = [
            ("formal/lean/HodgeComputer/Verify.lean", "def verifyMarker : Nat := 1\n"),
            ("formal/lean/HodgeComputer.lean", "import HodgeComputer.Verify\n"),
            ("formal/lean/lakefile.toml", 'name = "HodgeTestbed"\n'),
            ("formal/lean/HodgeTestbed/Extra.lean", "def x : Nat := 0\n"),
            ("docs/certificates.html", "<h1>bad</h1>\n"),
            ("scripts/proposals/check.py", "# tampered\n"),
            ("CONTRIBUTING.md", "# tampered\n"),
            ("data/open/instance.rec", "id: open\nq: 1\nF: X0**6\nA: Y1**6\n"),
            ("data/first/Solution.lean", "import HodgeTarget\n-- changed\n"),
        ]
        for idx, (rel, content) in enumerate(forbidden):
            with self.subTest(path=rel):
                self.commit_branch(f"bad-{idx}")
                self.add_minimal_solve()
                self.write(rel, content)
                self.git("add", ".")
                self.git("commit", "-qm", f"Tamper {rel}")
                head = self.git("rev-parse", "HEAD")
                with self.assertRaises(ValueError):
                    checker.read_proposal(self.base, head, "alice", self.policy)

    def test_combined_solve_rejects_deletions_and_executable_modes(self):
        self.commit_branch("bad-delete")
        self.add_minimal_solve()
        (self.root / "formal/lean/HodgeComputer/Constructions/Dependent.lean").unlink()
        self.git("add", "-A")
        self.git("commit", "-qm", "Delete companion")
        with self.assertRaises(ValueError):
            checker.read_proposal(self.base, self.git("rev-parse", "HEAD"), "alice", self.policy)

        self.commit_branch("bad-exec")
        self.add_minimal_solve()
        p = self.write("formal/lean/HodgeComputer/Constructions/Exec.lean", "def x : Nat := 0\n")
        os.chmod(p, 0o755)
        self.git("add", ".")
        self.git("commit", "-qm", "Executable companion")
        with self.assertRaises(ValueError):
            checker.read_proposal(self.base, self.git("rev-parse", "HEAD"), "alice", self.policy)

    def test_library_module_order_security_and_dependents(self):
        # Modifying Base must pull unchanged Dependent into the sandbox rebuild order.
        order, ext, staged = checker.library_module_order(
            self.root,
            {"HodgeComputer.Constructions.Base": b"import HodgeComputer.Verify\ndef baseMarker : Nat := 9\n"},
        )
        self.assertEqual(order, [
            "HodgeComputer.Constructions.Base",
            "HodgeComputer.Constructions.Dependent",
        ])
        self.assertEqual(ext, ["HodgeComputer.Verify"])
        self.assertEqual(set(staged), set(order))

        # Banned tokens, disallowed imports, missing imports, and cycles are rejected.
        bad_cases = [
            {"HodgeComputer.Constructions.Bad": b"theorem t : True := by sorry\n"},
            {"HodgeComputer.Constructions.Bad": b"axiom cheat : False\n"},
            {"HodgeComputer.Constructions.Bad": b"import Proposal.Helper\ndef x : Nat := 0\n"},
            {"HodgeComputer.Constructions.Bad": b"import HodgeTarget\ndef x : Nat := 0\n"},
            {"HodgeComputer.Constructions.Bad": b"import HodgeComputer.Constructions.NoSuchModule\n"},
            {
                "HodgeComputer.Constructions.CycA": b"import HodgeComputer.Constructions.CycB\n",
                "HodgeComputer.Constructions.CycB": b"import HodgeComputer.Constructions.CycA\n",
            },
        ]
        for case in bad_cases:
            with self.subTest(case=list(case)):
                with self.assertRaises(ValueError):
                    checker.library_module_order(self.root, case)

        # A base core module importing a modified Constructions module must be rejected.
        self.write("formal/lean/HodgeComputer/Verify.lean", "import HodgeComputer.Constructions.Base\n")
        with self.assertRaises(ValueError):
            checker.library_module_order(
                self.root,
                {"HodgeComputer.Constructions.Base": b"def baseMarker : Nat := 10\n"},
            )

    def test_book_keeps_project_history_out_of_the_text(self):
        sys.path.insert(0, str(ROOT / "scripts"))
        content_mod = load("content_mod", ROOT / "scripts/content.py")
        chapter = Path("docs/01-certificates.md")
        comment = "https://github.com/hodge-computer/sextics/discussions/12#discussioncomment-34"
        for source in (
            f"[theorem]({comment})", "See discussion #12.",
            "https://github.com/user-attachments/files/56/note.pdf",
            "[proof](https://github.com/hodge-computer/sextics/commit/0123456)",
        ):
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, "project history"):
                content_mod.render(source, root=self.root, source_path=chapter)
        self.write("scripts/verify.py", "")
        content_mod.render(
            "[paper](https://example.org/paper) [chapter](overview.md) "
            "[example](../data/first/instance.rec) [calculation](../scripts/verify.py)",
            root=self.root, source_path=self.root / chapter,
        )
        solution = content_mod.render(
            f"[source]({comment})", root=self.root, source_path=Path("data/first/solution.md"),
        )
        self.assertIn(comment, solution)

    def test_fragment_links_keep_their_book_or_solution_source(self):
        sys.path.insert(0, str(ROOT / "scripts"))
        content_mod = load("content_mod", ROOT / "scripts/content.py")
        source = "# Section one\n\nReturn to [this section](#section-one).\n"
        for source_path, proposed in [
            ("docs/01-certificates.md", False),
            ("data/first/solution.md", False),
            ("data/open/solution.md", True),
        ]:
            with self.subTest(source=source_path, proposed=proposed):
                if not proposed:
                    self.write(source_path, source)
                rendered = content_mod.render(
                    source, root=self.root, source_path=Path(source_path),
                    extra_files=[Path(source_path)] if proposed else [],
                )
                self.assertIn('<h1 id="section-one">', rendered)
                self.assertIn(
                    'href="https://github.com/hodge-computer/sextics/blob/main/'
                    + source_path + '#section-one"', rendered,
                )
                self.assertNotIn('href="#section-one"', rendered)

    def test_fragment_resolution_preserves_other_link_forms(self):
        sys.path.insert(0, str(ROOT / "scripts"))
        content_mod = load("content_mod", ROOT / "scripts/content.py")
        resolve = content_mod.link_resolver(self.root, Path("docs/01-certificates.md"))
        repository = "https://github.com/hodge-computer/sextics/blob/main/"
        cases = {
            "#section-one": repository + "docs/01-certificates.md#section-one",
            "?plain=1#section-one": repository + "docs/01-certificates.md?plain=1#section-one",
            "overview.md?plain=1#overview": repository + "docs/overview.md?plain=1#overview",
            "/docs/overview.md#overview": repository + "docs/overview.md#overview",
            "https://example.org/paper?version=2#theorem": "https://example.org/paper?version=2#theorem",
            "": "",
            "#": "#",
            "?plain=1": "?plain=1",
        }
        for link, expected in cases.items():
            with self.subTest(link=link):
                self.assertEqual(resolve(link), expected)

    def test_validate_book_index_and_companion_links(self):
        # Valid updated docs/index.json adding a brand-new book chapter passes.
        good_index = json.dumps({
            "overview": {"source": "docs/overview.md", "content": "docs/overview.html"},
            "pages": [
                {"id": "certificates", "source": "docs/01-certificates.md", "content": "docs/certificates.html"},
                {"id": "new-chapter", "source": "docs/06-new.md", "content": "docs/new.html"},
            ],
        }).encode()
        checker.validate_book_index(good_index, self.root, {"docs/06-new.md"})

        # Missing source, bad HTML path, or duplicate page ID is rejected.
        bad_indices = [
            {"overview": {"source": "docs/overview.md", "content": "docs/overview.html"},
             "pages": [{"id": "missing", "source": "docs/06-missing.md", "content": "docs/missing.html"}]},
            {"overview": {"source": "docs/overview.md", "content": "docs/overview.html"},
             "pages": [{"id": "badhtml", "source": "docs/01-certificates.md", "content": "evil.html"}]},
            {"overview": {"source": "docs/overview.md", "content": "docs/overview.html"},
             "pages": [
                 {"id": "dup", "source": "docs/01-certificates.md", "content": "docs/a.html"},
                 {"id": "dup", "source": "docs/01-certificates.md", "content": "docs/b.html"},
             ]},
        ]
        for payload in bad_indices:
            with self.subTest(payload=payload):
                with self.assertRaises(ValueError):
                    checker.validate_book_index(json.dumps(payload).encode(), self.root, set())

        # Companion library and book links in solution.md resolve cleanly via content.render extra_files.
        sys.path.insert(0, str(ROOT / "scripts"))
        content_mod = load("content_mod", ROOT / "scripts/content.py")
        html_out = content_mod.render(
            "# Proof\n\nUses [Helper](../../formal/lean/HodgeComputer/Constructions/NewPkg/Helper.lean) "
            "and [New Chapter](../../docs/06-new.md#section-one).\n",
            root=self.root,
            source_path=Path("data/open/solution.md"),
            extra_files=[
                Path("formal/lean/HodgeComputer/Constructions/NewPkg/Helper.lean"),
                Path("docs/06-new.md"),
            ],
        )
        self.assertIn("formal/lean/HodgeComputer/Constructions/NewPkg/Helper.lean", html_out)
        self.assertIn("docs/06-new.md#section-one", html_out)


class BookStatements(unittest.TestCase):
    def setUp(self):
        self.content = load("book_content", ROOT / "scripts/content.py")
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "docs").mkdir()
        self.first, self.second = "docs/one.md", "docs/two.md"
        self.index = {"pages": [{"source": self.first, "number": "1"},
                                {"source": self.second, "number": "2"}]}
        (self.root / self.first).write_text("## 1.1 Setup\n\nSee [@trace].\n\n`[@literal]`\n")
        self.lemma = "::: lemma trace Trace of \\(v\\)\n\nSee [@scope].\n\n:::\n\n*Proof.* Done.\n"
        self.scope = "## 2.2 Applications\n\n::: remark scope\n\nA comment.\n\n:::\n"
        (self.root / self.second).write_text("## 2.1 Maps\n\n" + self.lemma + "\n" + self.scope)

    def test_forward_references_and_renumbering(self):
        pages, refs = self.content.render_book(self.root, self.index)
        href = 'href="https://github.com/hodge-computer/sextics/blob/main/docs/two.md#trace"'
        self.assertIn(href + '>Lemma 2.1.1</a>', pages[self.first])
        self.assertIn('<code>[@literal]</code>', pages[self.first])
        self.assertIn('id="trace"', pages[self.second])
        self.assertIn('Trace of <span class="inline-math" data-math>v</span>', pages[self.second])
        self.assertIn('</section>\n<p><em>Proof.</em>', pages[self.second])
        self.assertEqual(refs['scope'], (self.second, 'Remark 2.2.1'))
        # A proposed edit is visible to the rest of the book and to its solution.
        new = "## 2.1 Maps\n\n::: definition map\n\nA map.\n\n:::\n\n" + self.lemma + "\n" + self.scope
        pages, refs = self.content.render_book(self.root, self.index, {self.second: new})
        solution = self.content.render("[@trace]", root=self.root,
                                       source_path="data/example/solution.md", references=refs)
        for html in [pages[self.first], pages[self.second], solution]:
            self.assertIn(href + '>Lemma 2.1.2</a>', html)
        self.assertEqual(refs['scope'], (self.second, 'Remark 2.2.1'))

    def test_invalid_statements(self):
        for body, error in [
            ("[@missing]", "unknown statement"),
            ("::: typo name\n\nText.\n\n:::", "invalid statement"),
            ("::: lemma trace\n\nText.\n\n:::", "duplicate statement label"),
            ("::: lemma a\n\nText.", "unclosed statement"),
            ("::: lemma a\n\n## 1.2 Next", "close the statement"),
            ("::: lemma a\n\n::: remark b\n\nText.\n\n:::\n\n:::", "invalid statement"),
            ("::: lemma a\n\n:::", "empty statement"),
            ("### Trace map\n\n::: lemma trace-map\n\nText.\n\n:::", "duplicate anchor"),
            ("## 1.1 Again", "duplicate section"),
        ]:
            with self.subTest(body=body), self.assertRaisesRegex(ValueError, error):
                self.content.render_book(self.root, self.index, {self.first: "## 1.1 Setup\n\n" + body})


class RenderedLinkChecks(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for name in (
            "scripts/check-content.py", "scripts/public_files.py",
            "infra/aws/public-files.json", "assets/routes.js", "assets/vendor/katex.min.js",
        ):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((ROOT / name).read_bytes())
        (self.root / "docs").mkdir()
        (self.root / "assets/atlas").mkdir()
        (self.root / "assets/atlas/index.json").write_text('{"records": []}')
        (self.root / "index.html").write_text(
            '<a href="#home">Home</a><a href="#main">Skip</a><main id="main"></main>'
        )
        (self.root / "docs/index.json").write_text(json.dumps({
            "pages": [{"id": "test", "source": "docs/test.md", "content": "docs/test.html"}],
        }))

    def check_links(self, links):
        (self.root / "docs/test.html").write_text(
            '<h2 id="heading">Heading</h2><h2 id="main">Content section</h2>'
            + ''.join('<a href="' + link + '">Reference</a>' for link in links)
        )
        return subprocess.run(
            [sys.executable, str(self.root / "scripts/check-content.py")],
            cwd=self.root, capture_output=True, text=True,
        )

    def test_canonical_links_and_app_routes_reach_the_heading(self):
        result = self.check_links([
            "https://github.com/hodge-computer/sextics/blob/main/docs/test.md?plain=1#heading",
            "#chapter/test/heading", "#technical-information/test/heading", "#leaderboard",
            "/docs/test.html#heading",
        ])
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_bare_fragments_and_missing_route_targets_are_rejected(self):
        cases = {
            "#heading": "unresolved fragment",
            "#main": "unresolved fragment",
            "https://github.com/hodge-computer/sextics/blob/main/docs/test.md#missing": "missing heading",
            "#technical-information/absent": "unknown chapter",
            "/docs/test.html#missing": "missing heading",
        }
        for link, message in cases.items():
            with self.subTest(link=link):
                result = self.check_links([link])
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)

    def test_skip_link_requires_its_shell_target(self):
        (self.root / "index.html").write_text('<a href="#main">Skip</a>')
        result = self.check_links([])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('missing heading #main in index.html', result.stderr)


if __name__ == "__main__":
    unittest.main()
