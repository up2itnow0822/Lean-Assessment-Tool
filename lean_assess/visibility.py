"""Name lookup through explicit, selected imports, independent of the scored edge count."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field

from .identifiers import parent_name
from .library import LIBRARY
from .names import Declaration, ModuleNames, Namespaces


@dataclass(slots=True)
class Visible:
    """Each source owns two bits, for public declarations and private additions."""

    public: int = 0
    internal: int = 0
    public_library: int = 0
    internal_library: int = 0

    def include(self, source: Visible, public: bool, include_private: bool) -> None:
        # A private import ends a re-export chain. Private declarations remain
        # visible through several modules only along consecutive import-all links.
        self.internal |= source.internal if include_private else source.public
        self.internal_library |= (
            source.internal_library if include_private else source.public_library
        )
        if public:
            self.public |= source.public
            self.public_library |= source.public_library

    def library_import(self, module: str, public: bool) -> None:
        mask = LIBRARY.modules.get(module, 0)
        self.internal_library |= mask
        if public:
            self.public_library |= mask


@dataclass
class ImportIndex:
    """Store each declaration once, even for a deep chain of forwarding files."""

    modules: dict[str, Visible] = field(default_factory=dict)
    providers: dict[str, dict[Declaration, int]] = field(default_factory=dict)
    aliases: dict[str, dict[str, int]] = field(default_factory=dict)
    namespaces: Namespaces = field(default_factory=Namespaces)
    inputs: set[str] = field(default_factory=set)

    def provide(self, names: ModuleNames, ordinal: int) -> Visible:
        shared = 1 << (2 * ordinal)
        private = shared << 1
        for name, decl in names.internal.items():
            if decl.inputs:
                self.inputs.add(name.rpartition(".")[2])
            variants = self.providers.setdefault(name, {})
            mask = shared if name in names.public else private
            self.namespaces.add(parent_name(name), mask)
            variants[decl] = variants[decl] | mask if decl in variants else mask
        for label, targets in names.aliases.items():
            self.namespaces.add(parent_name(label), shared)
            bindings = self.aliases.setdefault(label, {})
            for target in targets:
                bindings[target] = bindings.get(target, 0) | shared
        return Visible(shared, shared | private)

    def exports(self, label: str, mask: int) -> Iterator[str]:
        if mask and label in self.aliases:
            for name, providers in self.aliases[label].items():
                if providers & mask:
                    yield name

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
