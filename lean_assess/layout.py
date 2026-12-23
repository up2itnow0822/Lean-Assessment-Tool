"""Resolve Lean module labels only within a caller-selected set of source paths."""

from __future__ import annotations

import unicodedata
from bisect import bisect_left
from collections.abc import Iterable
from functools import cached_property
from pathlib import PurePosixPath, PureWindowsPath


def _root(value: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValueError("Source roots must be nonempty project-relative directory names")
    if any(unicodedata.category(c) in {"Cc", "Cs", "Cf", "Zl", "Zp"} for c in value):
        raise ValueError("Source roots cannot contain control characters")
    path = PurePosixPath(value)
    if (
        path.is_absolute()
        or ".." in path.parts
        or "\\" in value
        or PureWindowsPath(path.as_posix()).drive
    ):
        raise ValueError("Use a relative source root with forward slashes and no parent segments")
    return path.as_posix()


def normalize_roots(values: Iterable[str]) -> tuple[str, ...]:
    if not isinstance(values, (tuple, list)):
        raise ValueError("source_roots must be a list of project-relative directories")
    return tuple(sorted({_root(v) for v in values}))


class ModuleIndex:
    """Exact paths for explicit roots. Ambiguous aliases are never chosen by order."""

    def __init__(self, paths: Iterable[str], roots: tuple[str, ...] = ()):
        self.paths = tuple(paths)
        self.names: dict[str, str] = {}
        self.collisions: set[str] = set()
        self.unmatched = set(roots)
        self.hints: set[str] = set()
        self.ambiguous: set[str] = set()
        selected = set(roots or (".", "src", "lib"))
        for path in self.paths:
            stem = path.removesuffix(".lean")
            if "." in selected:
                self._add(".", stem, path)
            for i, c in enumerate(stem):
                if c == "/" and (root := stem[:i]) in selected:
                    self._add(root, stem[i + 1 :], path)

    def _add(self, root: str, key: str, path: str) -> None:
        self.unmatched.discard(root)
        if key in self.collisions:
            return
        if self.names.setdefault(key, path) != path:
            self.collisions.add(key)
            self.names.pop(key)

    @cached_property
    def _suffixes(self) -> list[str]:
        # Reverse once to look up a complete path suffix with binary search.
        return sorted(p.removesuffix(".lean")[::-1] for p in self.paths)

    def _matches(self, key: str) -> list[str]:
        """Two reversed paths suffice to distinguish an ambiguity from a unique hint."""
        exact = key[::-1]
        prefix = exact + "/"
        paths = self._suffixes
        i = bisect_left(paths, prefix)
        matches = [p for p in paths[i : i + 2] if p.startswith(prefix)]
        j = bisect_left(paths, exact)
        if j < len(paths) and paths[j] == exact:
            matches.append(exact)
        return matches

    def _hint(self, key: str, importer: str) -> None:
        if "/" not in key:
            return
        matches = self._matches(key)
        if len(matches) > 1:
            self.ambiguous.add(key)
            return
        if not matches or matches[0][::-1] + ".lean" == importer:
            return
        folder = matches[0][len(key) + 1 :][::-1] or "."
        try:
            self.hints.add(_root(folder))
        except ValueError:
            # A literal path valid on one host can still be an invalid portable setting.
            return

    def resolve(self, key: str, importer: str) -> str | None:
        if key in self.names:
            return self.names[key]
        if key in self.collisions:
            self.ambiguous.add(key)
        else:
            self._hint(key, importer)
        return None

    def notes(self) -> dict:
        result = {}
        if self.ambiguous:
            result["ambiguous_imports"] = len(self.ambiguous)
        if self.unmatched:
            result["unmatched_source_roots"] = sorted(self.unmatched)
        if self.hints:
            result["source_root_hints"] = sorted(self.hints)
        return result
