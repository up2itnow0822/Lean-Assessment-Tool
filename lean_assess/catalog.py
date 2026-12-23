"""An import index that only consults text already in the assessment scope."""

from __future__ import annotations

from .layout import ModuleIndex
from .lexer import lex
from .model import Source
from .names import Exports, ImportIndex, canonical
from .prop_types import PropNames
from .records import inferred_proof_record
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


def _exported(source: Source) -> Exports:
    names = {}
    scope, props = Scope(), PropNames()
    for cmd in commands(lex(source)):
        scope.update(cmd)
        props.update(cmd, scope)
        if cmd.kind not in TYPES | VALUES or not cmd.local_name():
            continue
        typ, body = cmd.signature()
        inferred = inferred_proof_record(cmd, typ, body, props)
        props.register(cmd, scope, typ, body, infer=False, proof_record=inferred)
        if scope.exposed(cmd):
            key = canonical(scope.name(cmd))
            names[key] = props.declarations[key]
    return names


def declaration_index(texts: dict[str, str], roots: tuple[str, ...] = ()) -> ImportIndex:
    """An imported data type can shadow a predicate from a wider namespace."""
    if not any("import" in s for s in texts.values()):
        return {}
    cache: dict[str, Exports] = {}
    index = {}
    for module, path in ModuleIndex(texts, roots).names.items():
        if path not in cache:
            cache[path] = _exported(Source(path, texts[path]))
        index[module] = cache[path]
    return index
