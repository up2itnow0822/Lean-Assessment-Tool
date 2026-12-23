"""An import index that only consults text already in the assessment scope."""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable

from .lexer import lex
from .model import Source
from .prop_types import is_predicate_type
from .syntax import TYPES, VALUES, Scope, commands


def module_key(name: str) -> str:
    """Use / between components so a quoted dot remains part of a filename."""
    if "/" in name:
        return ""
    if "«" not in name:
        return name.replace(".", "/")
    key = []
    quoted = False
    for ch in name:
        if ch == "«" and not quoted:
            quoted = True
        elif ch == "»" and quoted:
            quoted = False
        else:
            key.append("/" if ch == "." and not quoted else ch)
    return "" if quoted else "".join(key)


def module_names(paths: Iterable[str]) -> dict[str, str]:
    """Use an alias only when it identifies one file unambiguously."""
    candidates: dict[str, set[str]] = defaultdict(set)
    for path in paths:
        parts = path.removesuffix(".lean").split("/")
        candidates["/".join(parts)].add(path)
        if len(parts) > 1 and parts[0] in {"src", "lib"}:
            candidates["/".join(parts[1:])].add(path)
    return {k: next(iter(v)) for k, v in candidates.items() if len(v) == 1}


def _exported(source: Source) -> set[str]:
    names = set()
    scope = Scope()
    for cmd in commands(lex(source)):
        scope.update(cmd)
        if cmd.kind not in TYPES | VALUES or not scope.exposed(cmd):
            continue
        typ, _ = cmd.signature()
        if is_predicate_type(typ):
            names.add(scope.name(cmd))
    return names


def predicate_index(texts: dict[str, str]) -> dict[str, set[str]]:
    """Index public predicates with explicit signatures from directly imported modules."""
    exports = {}
    for path, text in texts.items():
        if "Prop" in text:
            exports[path] = _exported(Source(path, text))
    index: dict[str, set[str]] = defaultdict(set)
    for module, path in module_names(texts).items():
        for name in exports.get(path, ()):
            index[name].add(module)
    return index
