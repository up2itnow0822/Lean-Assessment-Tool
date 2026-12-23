"""Bounded file I/O with exclusive writes and descriptor-relative POSIX traversal."""

from __future__ import annotations

import os
import stat
from collections.abc import Iterator
from contextlib import contextmanager, suppress
from pathlib import Path

DESCRIPTORS = os.open in os.supports_dir_fd and hasattr(os, "O_NOFOLLOW")


def check_path(path: Path) -> None:
    for node in (path, *path.parents):
        if node.is_symlink():
            raise ValueError(f"Symlink paths are not allowed: {path}")


@contextmanager
def _parent(path: Path, *, create: bool = False) -> Iterator[tuple[int | None, str]]:
    full = Path(os.path.abspath(path))
    check_path(full)
    if not full.name:
        raise ValueError("A file or directory name is required")
    if not DESCRIPTORS:
        if create:
            full.parent.mkdir(parents=True, exist_ok=True)
        yield None, str(full)
        return
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open(full.anchor, flags)
    try:
        for part in full.parent.parts[1:]:
            if create:
                with suppress(FileExistsError):
                    os.mkdir(part, mode=0o700, dir_fd=fd)
            child = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd, full.name
    finally:
        os.close(fd)


def new_directory(path: Path) -> None:
    with _parent(path, create=True) as (parent, name):
        os.mkdir(name, mode=0o700, dir_fd=parent)


def write_new(path: Path, content: str) -> None:
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    with _parent(path) as (parent, name):
        fd = os.open(name, flags, 0o600, dir_fd=parent)
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as stream:
            stream.write(content)


def read_bytes(path: Path, limit: int) -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    with _parent(path) as (parent, name):
        fd = os.open(name, flags, dir_fd=parent)
        with os.fdopen(fd, "rb") as stream:
            if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
                raise ValueError(f"Expected a regular file: {path}")
            data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"{path.name} exceeds the {limit}-byte input limit")
    return data
