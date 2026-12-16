"""Write the proof in the flat layout used by the solve verifier.

The output directory must be new. This does not edit a checkout, create
a branch or submit anything.
"""

import argparse
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
INSTANCE = "klein-conjugate-invariant"


def export(destination):
    # Local imports gain the temporary Proposal namespace in the verifier.
    files = {}
    for path in sorted(HERE.glob("Klein*.lean")):
        name = "Solution.lean" if path.name == "KleinCertificate.lean" else path.name
        files[name] = re.sub(
            r"^import (Klein\w+)$", r"import Proposal.\1", path.read_text(), flags=re.M
        )
    if "Solution.lean" not in files:
        raise ValueError("Missing the final Lean module")

    # The same explanation can be read in the draft and on the instance page.
    text = (HERE / "argument.md").read_text()
    files["solution.md"] = (
        text.replace("KleinCertificate.lean", "Solution.lean")
        .replace(f"](../../../../data/{INSTANCE}/", "](")
        .replace("](../../../../data/", "](../")
        .replace("](../../../../formal/", "](../../formal/")
    )
    files["proof.json"] = json.dumps({
        "schemaVersion": 2,
        "instanceId": INSTANCE,
        "theorem": "Submission.certificate",
    }, indent=2) + "\n"

    destination.mkdir(parents=True, exist_ok=False)
    for name, content in files.items():
        (destination / name).write_text(content)
    print(f"Wrote {len(files)} files for data/{INSTANCE} to {destination}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory for the solution files")
    destination = parser.parse_args().destination
    try:
        export(destination)
    except FileExistsError:
        parser.error(f"Choose a new directory. {destination} already exists.")


if __name__ == "__main__":
    main()
