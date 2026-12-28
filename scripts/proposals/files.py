"""Solution files shared by PR routing, validation and local checks."""
import re


def is_proof_file(name):
    return name in ('solution.md', 'witness.json') or bool(re.fullmatch(r'[A-Z][A-Za-z0-9_]*\.lean', name))


def proof_files(folder):
    return sorted(p.name for p in folder.iterdir() if p.is_file() and is_proof_file(p.name))
