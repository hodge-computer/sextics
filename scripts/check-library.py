#!/usr/bin/env python3
"""Build/replay changed shared Lean modules and recheck their accepted applications."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proposals"))
from check import module_order, strip_comments
from sandbox import verify


def verification_plan(root, changed):
    """Select shared dependents and maintained solves affected by a tree diff."""
    lean = root / "formal/lean"
    sources = {
        p.relative_to(lean).with_suffix("").as_posix().replace("/", "."): p
        for p in lean.rglob("*.lean")
        if ".lake" not in p.relative_to(lean).parts
    }
    imports = {
        name: set(re.findall(r"^import\s+([^\n]+)", strip_comments(p.read_text()), re.M))
        for name, p in sources.items()
    }
    imports = {
        name: {item for line in lines for item in line.split()} for name, lines in imports.items()
    }
    affected = {
        Path(p).relative_to("formal/lean").with_suffix("").as_posix().replace("/", ".")
        for p in changed
        if p.startswith("formal/lean/") and p.endswith(".lean")
    }
    verifier_changed = any(
        p.startswith("scripts/proposals/") or
        p == "scripts/check-library.py"
        for p in changed
    )
    if verifier_changed or any(
        p.startswith("formal/lean/") and not p.endswith((".lean", ".md")) for p in changed
    ):
        affected.update(sources)
    while True:
        expanded = affected | {name for name, deps in imports.items() if deps & affected}
        if expanded == affected:
            break
        affected = expanded
    modules = sorted(affected & sources.keys())
    applications = []
    for receipt in sorted((root / "data").glob("*/acceptance.json")):
        folder = receipt.parent
        files = {p.name: p.read_bytes() for p in folder.glob("*.lean")}
        _, used = module_order(files)
        prefix = f"data/{folder.name}/"
        direct = any(
            p.startswith(prefix) and
            (p.endswith(".lean") or Path(p).name in ("instance.rec", "proof.json", "witness.json"))
            for p in changed
        )
        if direct or verifier_changed or (set(used) | {"HodgeComputer.Verify"}) & affected:
            applications.append(folder.name)
    return {"modules": modules, "instances": applications}


STANDARD_BATCH_SIZE = 6


def verification_jobs(plan, policy=None, *, batch_size=STANDARD_BATCH_SIZE):
    policy = policy or {}
    large_runner = policy.get("largeRunner", "ubuntu-24.04-16core-64gb")
    large_instances = set(policy.get("largeRunnerInstances", ()))
    jobs = (
        [{"phase": "shared", "instance": "", "instances": [], "label": "shared library", "runner": "ubuntu-24.04"}]
        if plan["modules"]
        else []
    )
    standard = [inst for inst in plan["instances"] if inst not in large_instances]
    large = [inst for inst in plan["instances"] if inst in large_instances]
    if standard:
        n_batches = (len(standard) + batch_size - 1) // batch_size
        for idx in range(n_batches):
            batch = standard[idx::n_batches]
            if len(batch) == 1:
                jobs.append(
                    {
                        "phase": "applications",
                        "instance": batch[0],
                        "instances": batch,
                        "label": batch[0],
                        "runner": "ubuntu-24.04",
                    }
                )
            else:
                jobs.append(
                    {
                        "phase": "applications",
                        "instance": "",
                        "instances": batch,
                        "label": f"batch {idx + 1}/{n_batches} ({len(batch)} solves)",
                        "runner": "ubuntu-24.04",
                    }
                )
    for instance in large:
        jobs.append(
            {
                "phase": "applications",
                "instance": instance,
                "instances": [instance],
                "label": instance,
                "runner": large_runner,
            }
        )
    return jobs


def replay_modules(root, modules):
    # leanchecker matches module-name prefixes. Import-only umbrella modules
    # contain nothing to replay and otherwise repeat their entire subtrees.
    result = []
    for module in modules:
        path = root / "formal/lean" / Path(*module.split(".")).with_suffix(".lean")
        declarations = re.sub(r"^import\s+[^\n]+", "", strip_comments(path.read_text()), flags=re.M)
        if declarations.strip():
            result.append(module)
    return result


def required_modules(root, instances, modules):
    required = set(modules) | {"HodgeComputer.Verify"}
    for instance in instances:
        files = {p.name: p.read_bytes() for p in (root / "data" / instance).glob("*.lean")}
        _, imports = module_order(files)
        required.update(imports)
    return sorted(required)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--phase", choices=("all", "build", "shared", "applications"), default="all")
    parser.add_argument("--instance", default="", help="Check one affected instance; omit to check all")
    parser.add_argument("--instances", default="", help="Check space-separated affected instances")
    parser.add_argument("--prepared", action="store_true", help="Use the shared build prepared by this CI run")
    args = parser.parse_args()
    changed = subprocess.check_output(
        ["git", "diff", "--name-only", args.base, "HEAD"], cwd=ROOT, text=True
    ).splitlines()
    plan = verification_plan(ROOT, changed)
    policy = json.loads((ROOT / ".github/solve-policy.json").read_text())
    if args.plan:
        print(json.dumps({**plan, "matrix": {"include": verification_jobs(plan, policy)}}))
        return
    requested = args.instances.split() if args.instances else ([args.instance] if args.instance else [])
    for item in requested:
        if item not in plan["instances"]:
            parser.error(f"--instance/--instances must name affected accepted solves (got {item!r})")
    lean = ROOT / "formal/lean"
    modules = plan["modules"] if args.phase != "applications" else []
    selected = (requested if requested else plan["instances"]) if args.phase != "shared" else []
    if not args.prepared and (modules or selected):
        subprocess.run(["lake", "build", *required_modules(ROOT, selected, modules)], cwd=lean, check=True)
    if args.phase == "build":
        print("Prepared shared Lean modules for all affected checks.")
        return
    replayed = replay_modules(ROOT, modules)
    for module in replayed:
        subprocess.run(["lake", "env", "leanchecker", "--verbose", module], cwd=lean, check=True)
    applications = 0
    for idx, instance_id in enumerate(selected, 1):
        if len(selected) > 1:
            print(f"=== [{idx}/{len(selected)}] Checking {instance_id} ===", flush=True)
        folder = ROOT / "data" / instance_id
        files = {p.name: p.read_bytes() for p in folder.glob("*.lean")}
        if (folder / "witness.json").exists():
            files["witness.json"] = (folder / "witness.json").read_bytes()
        order, used = module_order(files)
        with tempfile.TemporaryDirectory(prefix="hodge-library-") as temporary:
            verify(
                ROOT,
                files,
                yaml.safe_load((folder / "instance.rec").read_text()),
                json.loads((folder / "proof.json").read_text()),
                order,
                used,
                policy,
                Path(temporary),
                prepared=True,
            )
        applications += 1
        print(f"Checked protected application: {folder.name}", flush=True)
    print(
        f"Replayed {len(replayed)} shared modules and checked {applications} accepted applications."
    )


if __name__ == "__main__":
    main()
