"""Run all finite tests. The Lean replay is separate."""

from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import subprocess, sys, os
import flint

root = Path(__file__).resolve().parent
os.chdir(root)
py = sys.executable
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
os.environ["PYTHONPATH"] = str(root / "reference")
jobs = int(os.environ.get("JOBS", "4"))
if not __debug__ or jobs < 1:
    sys.exit("Enable Python assertions and use JOBS >= 1.")
print(sys.version.split()[0], "python-flint", flint.__version__, flush=True)


def run(cmd):
    call = [py, *cmd] if cmd[0] != "sh" else cmd
    proc = subprocess.run(call, text=True, stdout=subprocess.PIPE)
    if proc.returncode:
        print(proc.stdout, flush=True)
    proc.check_returncode()
    return proc.stdout


with TemporaryDirectory() as d:

    def sieve():
        return run(["sieve/sieve.py", d, "--jobs", str(min(jobs, 6))]) + run(
            ["sh", "join/replay.sh", d]
        )

    cmds = [["galois/zsearch.py", str(i), str(s)] for i in [1, 2] for s in [0, 1]]
    cmds += [
        ["wide/height.py", "galois"],
        ["wide/curve.py", "galois"],
        ["tangent/all.py"],
        ["galois/verify.py"],
        ["galois/lift.py"],
        ["wide/quadric.py"],
    ]
    cmds += [[f"exact/{s}.py"] for s in ["rank", "cubic", "mono"]]
    cmds += [
        [f"reference/{s}.py"] for s in ["standard", "good", "grading", "orbit", "twist"]
    ]
    with ThreadPoolExecutor(max_workers=jobs + 1) as pool:
        job = pool.submit(sieve)
        for cmd, res in zip(cmds, pool.map(run, cmds)):
            print(*cmd, flush=True)
            print(res.rstrip(), flush=True)
        print(job.result().rstrip(), flush=True)
print("All arithmetic replays passed.")
