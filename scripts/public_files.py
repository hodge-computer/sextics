"""The public path boundary shared by packaging and content link validation."""

import json
from pathlib import Path, PurePosixPath

POLICY = json.loads(
    (Path(__file__).resolve().parents[1] / "infra/aws/public-files.json").read_text()
)


def is_safe_path(name):
    path = PurePosixPath(name)
    return (
        bool(path.parts)
        and not path.is_absolute()
        and all(
            part and not part.startswith(".") and "\\" not in part and "\0" not in part
            for part in path.parts
        )
    )


def is_public(name):
    path = PurePosixPath(name)
    return (
        is_safe_path(name)
        and (str(path) in POLICY["files"] or path.parts[0] in POLICY["roots"])
        and path.suffix.lower() in POLICY["extensions"]
    )


def checked_file(root, name):
    path = root / name
    for part in [path, *path.parents]:
        if part == root:
            break
        if part.is_symlink():
            raise ValueError(f"Public symlink refused: {part}")
    if not path.resolve().is_relative_to(root.resolve()) or not path.is_file():
        raise ValueError(f"Missing or unsafe public file: {name}")
    return path


def selected_meshes(site):
    """Only the homepage trace is shipped. The browser generates every surface."""
    home = json.loads(checked_file(site, "assets/home-scene.json").read_text())
    name = PurePosixPath("assets") / home["render"]["curves"]
    if name.parent != PurePosixPath("assets/meshes") or not is_public(str(name)):
        raise ValueError(f"Unsafe curve path: {name}")
    checked_file(site, name)
    return {name.as_posix()}
