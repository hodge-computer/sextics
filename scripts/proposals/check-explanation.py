#!/usr/bin/env python3
"""Render a proposal's explanation (and any companion book prose) using trusted code, before preparing Lean."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from check import ROOT, companion_kind, git, read_proposal, require
from files import proof_files
sys.path.insert(0, str(ROOT / 'scripts'))
from content import render, render_book


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--base')
    mode.add_argument('--instance', help='Check the explanation in a local instance folder')
    parser.add_argument('--head')
    parser.add_argument('--author')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    companions = {}
    if args.instance:
        rid = args.instance
        require(rid in json.loads((ROOT / 'data/catalogue.json').read_text())['instanceIds'],
                'Choose an existing instance ID')
        local = ROOT / 'data' / rid
        files = {name: (local / name).read_bytes() for name in proof_files(local)}
        require('solution.md' in files, 'Missing solution.md')
    else:
        require(args.head and args.author, 'Provide --head and --author with --base')
        require(git('rev-parse', 'HEAD').decode().strip() == args.base,
                'Run the checker from the trusted base checkout')
        policy = json.loads((ROOT / '.github/solve-policy.json').read_text())
        rid, files, _, companions = read_proposal(args.base, args.head, args.author, policy)
    subprocess.run([sys.executable, str(ROOT / 'scripts/build-content.py')], cwd=ROOT, check=True)
    folder = Path('data') / rid
    extra_files = [folder / name for name in files] + [Path(p) for p in companions]
    index = json.loads(companions.get('docs/index.json') or (ROOT / 'docs/index.json').read_bytes())
    documents = {rel: raw.decode() for rel, raw in companions.items() if companion_kind(rel) == 'book_doc'}
    chapters, references = render_book(ROOT, index, documents, extra_files)
    rendered = render(files['solution.md'].decode(), root=ROOT, references=references,
                      source_path=folder / 'solution.md',
                      extra_files=extra_files)
    args.output.mkdir(parents=True, exist_ok=True)
    path = args.output / 'solution.html'
    path.write_text(rendered)
    check_args = [sys.executable, str(ROOT / 'scripts/check-content.py'),
                  '--explanation', str(path)]
    if 'docs/index.json' in companions:
        index_path = args.output / 'docs-index.json'
        index_path.write_bytes(companions['docs/index.json'])
        check_args += ['--index', str(index_path)]
    if documents or 'docs/index.json' in companions:
        # An edit in one chapter can affect citations in any of the others.
        docs_dir = args.output / 'docs'
        docs_dir.mkdir(parents=True, exist_ok=True)
        for rel, source in documents.items():
            if rel not in chapters:
                chapters[rel] = render(source, root=ROOT, source_path=rel,
                                       extra_files=extra_files, references=references)
        for rel, content in chapters.items():
            doc_html = docs_dir / (Path(rel).stem + '.html')
            doc_html.write_text(content)
            check_args += ['--doc', f'{rel}={doc_html}']
    subprocess.run(check_args, cwd=ROOT, check=True)
    print(f'{folder}/solution.md: explanation links and displayed mathematics passed.')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, UnicodeError) as error:
        raise SystemExit(str(error)) from None
