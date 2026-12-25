"""An import index that only consults text already in the assessment scope."""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterator
from typing import NamedTuple

from .bundled import packaged, verified
from .graph import components
from .headers import header_parts
from .layout import ModuleIndex
from .lexer import Lexer
from .model import Source
from .names import ModuleNames
from .visibility import ImportIndex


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


class Dependency(NamedTuple):
    target: str
    public: bool
    include_private: bool


class Header(NamedTuple):
    module: bool
    imports: list[Dependency]


def _header(source: Source) -> Header:
    lexer = Lexer(source)
    lexer.scan(header=True)
    words = lexer.out.tokens
    module = bool(words and words[0].value == "module")
    imports = []
    for part in header_parts(words):
        if part.name:
            public = not module or words[part.start].value == "public"
            all_names = words[part.head + 1].value == "all"
            imports.append(Dependency(module_key(part.name.value), public, all_names))
    return Header(module, imports)


def _dependencies(header: Header, aliases: dict[str, str], excluded: set[str]) -> set[str]:
    """Plan through missing release files to any selected public dependencies."""
    stack = [edge.target for edge in header.imports]
    visited: set[str] = set()
    paths = set()
    while stack:
        key = stack.pop()
        if key in visited or key in excluded:
            continue
        visited.add(key)
        if key in aliases:
            paths.add(aliases[key])
        elif entry := packaged(key):
            stack.extend(entry.imports)
    return paths


class Catalog:
    """Visit dependencies first so their final inferred types are available to clients."""

    def __init__(self, texts: dict[str, str], roots: tuple[str, ...], *, release: bool = False):
        layout = ModuleIndex(texts, roots)
        self.aliases = layout.names
        self.confirmed = {
            path: key for key, path in self.aliases.items() if release or verified(key, texts[path])
        }
        self.headers = {p: _header(Source(p, text)) for p, text in texts.items()}
        self.edges = {
            p: _dependencies(h, self.aliases, layout.collisions) for p, h in self.headers.items()
        }
        used = {path for links in self.edges.values() for path in links}
        self.ordinals = {p: i for i, p in enumerate(sorted(used))}
        self.keys: dict[str, list[str]] = defaultdict(list)
        for key, path in self.aliases.items():
            self.keys[path].append(key)
        selected = frozenset(self.aliases) | layout.collisions
        self.index = ImportIndex(selected=selected, next_slot=len(used))

    def groups(self) -> Iterator[set[str]]:
        yield from reversed(list(components(self.edges)))

    def publish(self, path: str, names: ModuleNames, group: set[str]) -> None:
        if path not in self.ordinals:
            return
        header = self.headers[path]
        if not header.module:
            # Legacy files never expose private names, even through import all.
            names = ModuleNames(
                names.public,
                names.public,
                names.aliases,
                syntax=names.syntax,
                alternatives=names.alternatives,
            )
        view = self.index.provide(names, self.ordinals[path], self.confirmed.get(path, ""))
        for edge in header.imports:
            target = self.aliases.get(edge.target)
            if target and target not in group:
                view.include(self.index.modules[edge.target], edge.public, edge.include_private)
            elif not target:
                if dependency := self.index.view(edge.target):
                    view.include(dependency, edge.public, edge.include_private)
                else:
                    view.library_import(edge.target, edge.public)
        for key in self.keys[path]:
            self.index.modules[key] = view
