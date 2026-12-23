"""Bounded, deterministic discovery of local Lean sources without following links."""

from __future__ import annotations

import fnmatch
import os
import stat
import sys
from collections.abc import Iterator
from pathlib import Path

from .evidence import visible
from .model import Source

MAX_FILE = 2 * 1024 * 1024
MAX_BYTES = 128 * 1024 * 1024
MAX_FILES = 20000
SKIP = {".git", ".hg", ".svn", ".lake", ".venv", "node_modules", "__pycache__", ".lean-assess"}


def _check_path(path: Path) -> None:
    for node in (path, *path.parents):
        if node.is_symlink():
            raise ValueError(f"Symlink inputs are not allowed: {path}")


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


def discover(paths: list[str], exclude: tuple[str, ...]) -> list[tuple[str, Path]]:
    roots = [Path(os.path.abspath(path)) for path in paths]
    for root in roots:
        _check_path(root)
    common = Path(os.path.commonpath([p if p.is_dir() else p.parent for p in roots]))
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


def read_bytes(path: Path, limit: int) -> bytes:
    _check_path(path.absolute())
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    with os.fdopen(os.open(path, flags), "rb") as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise ValueError(f"Expected a regular file: {path}")
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"{path.name} exceeds the {limit}-byte input limit")
    return data


def decode(path: str, data: bytes) -> Source:
    if len(data) > MAX_FILE:
        raise ValueError(f"{path} exceeds the {MAX_FILE}-byte source limit")
    if b"\0" in data:
        raise ValueError(f"NUL character in {path}")
    try:
        return Source(path, data.decode("utf-8"))
    except UnicodeDecodeError as exc:
        raise ValueError(f"{path} is not valid UTF-8 at byte {exc.start}") from exc


def read_sources(paths: list[str], exclude: tuple[str, ...]) -> Iterator[Source]:
    if paths == ["-"]:
        yield decode("Stdin.lean", sys.stdin.buffer.read(MAX_FILE + 1))
        return
    if "-" in paths:
        raise ValueError("Use stdin (-) by itself")
    total = 0
    for name, path in discover(paths, exclude):
        data = read_bytes(path, MAX_FILE)
        total += len(data)
        if total > MAX_BYTES:
            raise ValueError("Project exceeds 128 MiB. Scan a smaller scope.")
        yield decode(name, data)
