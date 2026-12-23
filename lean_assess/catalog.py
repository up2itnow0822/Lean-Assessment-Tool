"""An import index that only consults text already in the assessment scope."""

from __future__ import annotations

from .layout import ModuleIndex
from .lexer import lex
from .model import Source
from .names import ModuleNames
from .prop_types import PropNames
from .records import register
from .syntax import TYPES, VALUES, Scope, commands
from .visibility import Contents, Dependency, ImportIndex, build_index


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


def _exported(source: Source) -> Contents:
    imports = []
    scope, props = Scope(), PropNames()
    for cmd in commands(lex(source)):
        scope.update(cmd)
        props.update(cmd, scope)
        if cmd.imported:
            public = not scope.module or "public" in cmd.modifiers
            imports.append(Dependency(module_key(cmd.imported.value), public, cmd.imports_all))
        if cmd.kind not in TYPES | VALUES or not cmd.local_name():
            continue
        typ, body = cmd.signature()
        register(cmd, scope, typ, body, props, infer=False)
    if not scope.module:
        # Legacy files do not supply private declarations through import all.
        return Contents(ModuleNames(props.names.public, props.names.public), imports)
    return Contents(props.names, imports)


def declaration_index(texts: dict[str, str], roots: tuple[str, ...] = ()) -> ImportIndex:
    """An imported data type can shadow a predicate from a wider namespace."""
    if not any("import" in s for s in texts.values()):
        return ImportIndex()
    aliases = ModuleIndex(texts, roots).names
    files = {path: _exported(Source(path, texts[path])) for path in sorted(set(aliases.values()))}
    return build_index(aliases, files)
