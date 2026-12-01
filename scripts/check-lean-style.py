#!/usr/bin/env python3
"""Check lightweight formatting and whitespace hygiene across tracked Lean files."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

TOP_LEVEL_CMD_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|omit)\b"
)
STRUCT_START_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:structure|class|inductive)\b"
)
TACTIC_OPEN_RE = re.compile(r":=\s*by\b|\bby\s*$")

CODE_TOKEN_RE = re.compile(r'--|/-|r#+"|"|«[^»]*»|\'(?:\\.|[^\'\\])\'')
BLOCK_TOKEN_RE = re.compile(r'/-|-/')
STRING_TOKEN_RE = re.compile(r'\\.|"')


def tracked_lean_files(root: Path) -> list[Path]:
    """Return all tracked .lean files under formal/lean/ and data/."""
    try:
        out = subprocess.check_output(
            ["git", "ls-files", "--", "formal/lean", "data"],
            cwd=root,
            text=True,
            stderr=subprocess.DEVNULL,
        )
        return sorted(root / rel for rel in out.splitlines() if rel.endswith(".lean"))
    except (OSError, subprocess.CalledProcessError):
        found = []
        for base in (root / "formal/lean", root / "data"):
            if not base.exists():
                continue
            for path in base.rglob("*.lean"):
                if ".lake" not in path.relative_to(root).parts:
                    found.append(path)
        return sorted(found)


def lex_lean_lines(text: str) -> list[dict]:
    """Lex Lean 4 source line-by-line, tracking comments, strings, and guillemets."""
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]

    result = []
    block_depth = 0
    in_string = False
    raw_string_hashes = None  # None when not in r#"..."#, else int count of '#'

    for line in lines:
        start_bc = block_depth > 0
        start_str = in_string or raw_string_hashes is not None
        is_blank = line.strip() == ""
        indent = len(line) - len(line.lstrip(" ")) if not is_blank else 0

        # Fast path for plain code lines with no comment/string/guillemet delimiters
        if (
            not start_bc
            and not start_str
            and "--" not in line
            and "/-" not in line
            and '"' not in line
            and "«" not in line
        ):
            code_stripped = line.strip()
            result.append(
                {
                    "raw": line,
                    "start_bc": False,
                    "end_bc": False,
                    "start_str": False,
                    "end_str": False,
                    "is_blank": is_blank,
                    "has_code": bool(code_stripped),
                    "indent": indent,
                    "code_stripped": code_stripped,
                }
            )
            continue

        code_parts = []
        i = 0
        n = len(line)

        while i < n:
            if raw_string_hashes is not None:
                delim = '"' + "#" * raw_string_hashes
                pos = line.find(delim, i)
                if pos == -1:
                    break
                i = pos + len(delim)
                raw_string_hashes = None
                code_parts.append('"')
                continue

            if in_string:
                m = STRING_TOKEN_RE.search(line, i)
                if m is None:
                    break
                if m.group(0) == '"':
                    in_string = False
                    code_parts.append('"')
                i = m.end()
                continue

            if block_depth > 0:
                m = BLOCK_TOKEN_RE.search(line, i)
                if m is None:
                    break
                if m.group(0) == "/-":
                    block_depth += 1
                else:
                    block_depth -= 1
                i = m.end()
                continue

            m = CODE_TOKEN_RE.search(line, i)
            if m is None:
                code_parts.append(line[i:])
                break

            tok = m.group(0)
            start = m.start()
            code_parts.append(line[i:start])

            if tok == "--":
                break
            if tok == "/-":
                block_depth += 1
                i = m.end()
                continue
            if tok.startswith("r#"):
                prev = line[start - 1] if start > 0 else " "
                if not (prev.isalnum() or prev in "_'"):
                    raw_string_hashes = len(tok) - 2
                    code_parts.append('"')
                    i = m.end()
                else:
                    code_parts.append("r")
                    i = start + 1
                continue
            if tok == '"':
                in_string = True
                code_parts.append('"')
                i = m.end()
                continue
            if tok.startswith("'"):
                prev = line[start - 1] if start > 0 else " "
                if not (prev.isalnum() or prev in "_'"):
                    code_parts.append("'x'")
                    i = m.end()
                else:
                    code_parts.append("'")
                    i = start + 1
                continue
            # Guillemet identifier «...»
            code_parts.append(tok)
            i = m.end()

        code_stripped = "".join(code_parts).strip()
        result.append(
            {
                "raw": line,
                "start_bc": start_bc,
                "end_bc": block_depth > 0,
                "start_str": start_str,
                "end_str": in_string or raw_string_hashes is not None,
                "is_blank": is_blank,
                "has_code": bool(code_stripped),
                "indent": indent,
                "code_stripped": code_stripped,
            }
        )

    return result


def check_file(path: Path, root: Path = ROOT) -> list[str]:
    """Return a list of style violations for a single Lean file."""
    label = path.relative_to(root).as_posix() if path.is_relative_to(root) else str(path)
    raw = path.read_bytes()
    issues = []

    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return [f"{label}:1: file is not valid UTF-8 ({exc})"]

    if "\r" in text:
        issues.append(f"{label}:1: CRLF or CR line ending found; use LF only")
        text = text.replace("\r\n", "\n").replace("\r", "\n")

    if text and not text.endswith("\n"):
        issues.append(f"{label}:{text.count(chr(10)) + 1}: missing final newline at EOF")

    if text.endswith("\n\n"):
        issues.append(f"{label}:{text.count(chr(10))}: trailing blank line at EOF")

    meta = lex_lean_lines(text)
    in_mutual = False
    in_struct = False
    struct_tactic_indent = None
    blank_run = 0

    for idx, m in enumerate(meta):
        lineno = idx + 1
        line = m["raw"]
        outer = not m["start_bc"] and not m["start_str"]

        if "\t" in line:
            issues.append(f"{label}:{lineno}: tab character found; use spaces")

        if not m["start_str"] and not m["end_str"] and line.endswith((" ", "\t")):
            issues.append(f"{label}:{lineno}: trailing whitespace")

        if outer and not m["is_blank"]:
            if m["indent"] == 0 and m["has_code"]:
                cs = m["code_stripped"]
                if cs == "mutual" or cs.startswith("mutual "):
                    in_mutual = True
                    in_struct = False
                    struct_tactic_indent = None
                elif in_mutual and (cs == "end" or cs.startswith("end ")):
                    in_mutual = False
                    struct_tactic_indent = None
                elif STRUCT_START_RE.match(cs):
                    in_struct = True
                    struct_tactic_indent = None
                else:
                    in_struct = False
                    struct_tactic_indent = None
            elif in_struct and m["has_code"]:
                if struct_tactic_indent is not None and m["indent"] <= struct_tactic_indent:
                    struct_tactic_indent = None
                if TACTIC_OPEN_RE.search(m["code_stripped"]):
                    struct_tactic_indent = m["indent"]
            elif not in_mutual and m["indent"] == 1 and m["has_code"] and TOP_LEVEL_CMD_RE.match(m["code_stripped"]):
                issues.append(f"{label}:{lineno}: top-level declaration starts at column 1")

        if outer and m["is_blank"]:
            blank_run += 1
            if blank_run == 2:
                issues.append(f"{label}:{lineno}: 2+ consecutive blank lines")
            if blank_run == 1:
                nxt_idx = idx + 1
                while (
                    nxt_idx < len(meta)
                    and meta[nxt_idx]["is_blank"]
                    and not meta[nxt_idx]["start_bc"]
                    and not meta[nxt_idx]["start_str"]
                ):
                    nxt_idx += 1
                if nxt_idx < len(meta):
                    nxt = meta[nxt_idx]
                    in_struct_fields = in_struct and struct_tactic_indent is None
                    is_col1_cmd = (
                        not in_mutual
                        and nxt["indent"] == 1
                        and nxt["has_code"]
                        and bool(TOP_LEVEL_CMD_RE.match(nxt["code_stripped"]))
                    )
                    if not in_mutual and not in_struct_fields and not is_col1_cmd and nxt["indent"] > 0:
                        if nxt["code_stripped"].startswith("·"):
                            issues.append(f"{label}:{lineno}: blank line before '·' bullet")
                        else:
                            issues.append(f"{label}:{lineno}: blank line inside indented command/tactic block")
        else:
            blank_run = 0

    return issues


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "files",
        nargs="*",
        type=Path,
        help="Optional Lean files to check (defaults to tracked repo Lean files)",
    )
    args = parser.parse_args(argv)

    paths = [p.resolve() for p in args.files] if args.files else tracked_lean_files(ROOT)
    all_issues = []
    for path in paths:
        all_issues.extend(check_file(path, ROOT))

    for issue in all_issues:
        print(issue)

    if all_issues:
        print(f"Found {len(all_issues)} Lean style issue(s) across {len(paths)} files.", file=sys.stderr)
        return 1

    print(f"Lean style check passed across {len(paths)} files.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
