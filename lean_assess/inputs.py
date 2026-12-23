"""Bounded, deterministic discovery of local Lean sources without following links."""

from __future__ import annotations

import fnmatch
import os
import sys
from collections.abc import Iterator
from pathlib import Path

from .evidence import visible
from .local_io import check_path, read_bytes
from .model import Source

MAX_FILE = 2 * 1024 * 1024
MAX_BYTES = 128 * 1024 * 1024
MAX_FILES = 20000
SKIP = {".git", ".hg", ".svn", ".lake", ".venv", "node_modules", "__pycache__", ".lean-assess"}


def _raise(error: OSError) -> None:
    raise error


def _walk(root: Path) -> Iterator[Path]:
    if root.is_file():
        if root.suffix != ".lean":
            raise ValueError(f"Expected a .lean input file: {root}")
        yield root
        return
    if not root.is_dir():
        raise ValueError(f"Expected a regular file or directory: {root}")
    for base, dirs, files in os.walk(root, followlinks=False, onerror=_raise):
        parent = Path(base)
        dirs[:] = sorted(d for d in dirs if d not in SKIP and not (parent / d).is_symlink())
        for name in sorted(files):
            path = parent / name
            if name.endswith(".lean") and not path.is_symlink():
                yield path


def _input_path(path: str | Path) -> Path:
    if path == "":
        raise ValueError(
            "An empty input path or project root is invalid. Use . for the current directory."
        )
    # Reject a symlink even when a following ".." would remove it lexically.
    raw = Path(path).absolute()
    check_path(raw)
    # Ask the OS about the exact supplied spelling before collapsing missing,
    # non-directory or trailing-slash components into a different valid file.
    os.stat(path, follow_symlinks=False)
    normalized = Path(os.path.abspath(raw))
    if normalized != raw:
        check_path(normalized)
    return normalized


def _report_root(roots: list[Path], project_root: str | Path | None) -> Path:
    """An explicit root changes labels, never the files eligible for traversal."""
    if project_root is None:
        return Path(os.path.commonpath([p if p.is_dir() else p.parent for p in roots]))
    anchor = _input_path(project_root)
    if not anchor.is_dir():
        raise ValueError("--project-root requires an existing directory")
    for path in roots:
        if not path.is_relative_to(anchor):
            raise ValueError(f"Input is outside --project-root: {path}")
    return anchor


def discover(
    paths: list[str], exclude: tuple[str, ...], project_root: str | Path | None = None
) -> list[tuple[str, Path]]:
    roots = [_input_path(path) for path in paths]
    common = _report_root(roots, project_root)
    found = {}
    for root in roots:
        for path in _walk(root):
            relative = path.relative_to(common).as_posix()
            if visible(relative) != relative:
                raise ValueError("Input path contains invisible control characters")
            if not any(fnmatch.fnmatchcase(relative, pattern) for pattern in exclude):
                found[relative] = path
            if len(found) > MAX_FILES:
                raise ValueError(f"More than {MAX_FILES} Lean files. Scan a smaller scope.")
    if not found:
        raise ValueError("No .lean files found in scope")
    return sorted(found.items())


def decode(path: str, data: bytes) -> Source:
    if len(data) > MAX_FILE:
        raise ValueError(f"{path} exceeds the {MAX_FILE}-byte source limit")
    if b"\0" in data:
        raise ValueError(f"NUL character in {path}")
    try:
        return Source(path, data.decode("utf-8"))
    except UnicodeDecodeError as exc:
        raise ValueError(f"{path} is not valid UTF-8 at byte {exc.start}") from exc


def read_sources(
    paths: list[str], exclude: tuple[str, ...], project_root: str | Path | None = None
) -> Iterator[Source]:
    if paths == ["-"]:
        if project_root is not None:
            raise ValueError("--project-root requires file inputs. Omit it for stdin.")
        yield decode("Stdin.lean", sys.stdin.buffer.read(MAX_FILE + 1))
        return
    if "-" in paths:
        raise ValueError("Use stdin (-) by itself")
    total = 0
    for name, path in discover(paths, exclude, project_root):
        data = read_bytes(path, MAX_FILE)
        total += len(data)
        if total > MAX_BYTES:
            raise ValueError("Project exceeds 128 MiB. Scan a smaller scope.")
        yield decode(name, data)
