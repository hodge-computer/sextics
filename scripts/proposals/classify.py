#!/usr/bin/env python3
"""Distinguish solve submissions from owner-reviewed source maintenance."""
import argparse
from pathlib import Path
import re
import subprocess

from files import is_proof_file

ROOT = Path(__file__).resolve().parents[2]


def classify(base, head):
    if not all(re.fullmatch(r'[0-9a-f]{40}', sha) for sha in (base, head)):
        raise ValueError('Use immutable full commit SHAs')
    raw = subprocess.check_output(['git', 'diff', '--name-only', '--no-renames',
                                   '-z', base+'...'+head], cwd=ROOT).decode()
    for path in raw.split('\0'):
        match = re.fullmatch(r'data/([^/]+)/([^/]+)', path)
        if not match or not is_proof_file(match[2]):
            continue
        # Only the trusted base can establish acceptance. Repository build
        # verifies maintenance of existing solves.
        result = subprocess.run(['git', 'cat-file', '-e', f'{base}:data/{match[1]}/acceptance.json'],
                                cwd=ROOT, capture_output=True)
        if result.returncode:
            return 'solve'
    return 'maintenance'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base', required=True)
    parser.add_argument('--head', required=True)
    args = parser.parse_args()
    print(classify(args.base, args.head))
