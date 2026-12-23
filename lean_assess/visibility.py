"""Name lookup through explicit, selected imports, independent of the scored edge count."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import NamedTuple

from .graph import components
from .names import Declaration, ModuleNames


class Dependency(NamedTuple):
    target: str
    public: bool
    include_private: bool


@dataclass(slots=True)
class Contents:
    names: ModuleNames
    imports: list[Dependency]


@dataclass(slots=True)
class Visible:
    """Each source owns two bits, for public declarations and private additions."""

    public: int = 0
    internal: int = 0

    def include(self, source: Visible, public: bool, include_private: bool) -> None:
        # A private import ends a re-export chain. Private declarations remain
        # visible through several modules only along consecutive import-all links.
        self.internal |= source.internal if include_private else source.public
        if public:
            self.public |= source.public


@dataclass
class ImportIndex:
    """Store each declaration once, even for a deep chain of forwarding files."""

    modules: dict[str, Visible] = field(default_factory=dict)
    providers: dict[str, dict[Declaration, int]] = field(default_factory=dict)

    def provide(self, names: ModuleNames, ordinal: int) -> Visible:
        shared = 1 << (2 * ordinal)
        private = shared << 1
        for name, decl in names.internal.items():
            variants = self.providers.setdefault(name, {})
            mask = shared if name in names.public else private
            variants[decl] = variants[decl] | mask if decl in variants else mask
        return Visible(shared, shared | private)

    def find(self, name: str, mask: int) -> Declaration | None:
        if not mask or name not in self.providers:
            return None
        result = None
        for declaration, providers in self.providers[name].items():
            if providers & mask:
                # Conflicting visible definitions cannot establish a proof.
                if result is not None:
                    return Declaration(False)
                result = declaration
        return result


def build_index(aliases: dict[str, str], files: dict[str, Contents]) -> ImportIndex:
    index = ImportIndex()
    views = {path: index.provide(files[path].names, i) for i, path in enumerate(sorted(files))}
    index.modules = {key: views[path] for key, path in aliases.items()}
    edges = {
        path: {aliases[e.target] for e in contents.imports if e.target in aliases}
        for path, contents in files.items()
    }
    # Resolve dependencies first. For invalid cyclic projects retain direct
    # evidence but do not infer a re-export through the same component.
    for group in reversed(list(components(edges))):
        for path in group:
            for edge in files[path].imports:
                target = aliases.get(edge.target)
                if target and target not in group:
                    views[path].include(views[target], edge.public, edge.include_private)
    return index
