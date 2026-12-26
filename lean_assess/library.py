"""Look up recorded function inputs and names through the public import graph."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from pathlib import Path

from .identifiers import parent_name
from .init_shapes import attach_layouts
from .names import Declaration, Exports, Parameter, Shape


@dataclass(slots=True)
class Library:
    declarations: Exports = field(default_factory=dict)
    providers: dict[str, int] = field(default_factory=dict)
    receivers: dict[str, int] = field(default_factory=dict)
    modules: dict[str, int] = field(default_factory=dict)
    symbols: dict[str, int] = field(default_factory=dict)
    protected: set[str] = field(default_factory=set)
    builtins: dict[str, Shape] = field(default_factory=dict)

    def find(self, name: str, visible: int) -> Declaration | None:
        provider = self.providers.get(name)
        if provider is None or (provider and not provider & visible):
            return None
        return self.declarations[name]

    def receiver(self, name: str, visible: int) -> bool:
        provider = self.receivers.get(name)
        return provider is not None and (not provider or bool(provider & visible))

    def symbol(self, name: str, visible: int, protected: bool) -> bool:
        provider = self.symbols.get(name)
        if provider is None or (provider and not provider & visible):
            return False
        return protected or name not in self.protected

    def _catalog(self, provider: int, namespace: str, visibility: str, labels: list[str]) -> None:
        prefix = "" if namespace == "_root_" else namespace + "."
        for label in labels:
            name = prefix + label
            self.symbols[name] = provider
            if visibility == "protected":
                self.protected.add(name)

    def _signature(self, provider: int, name: str, columns: list[str]) -> None:
        visibility, roles, *labels = columns
        if roles == "names":
            self._catalog(provider, name, visibility, labels)
            return
        prior = self.declarations.get(name, Declaration(False, protected=visibility == "protected"))
        self.providers[name] = provider
        if roles == "elements":
            self.declarations[name] = replace(
                prior, element_result="_root_." + labels[0], element_operation=name
            )
            return
        if roles == "access":
            self.declarations[name] = replace(prior, operation=name)
            return
        if roles == "->":
            self.declarations[name] = replace(prior, receiver_type=labels[0])
            return
        if "R" in roles:
            owner = parent_name(name)
            mask = self.receivers.get(owner, provider)
            # Any Init method makes this type known without further imports.
            self.receivers[owner] = mask | provider if mask and provider else 0
        same = roles.endswith("=")
        roles, _, defaults = roles.removesuffix("=").partition("/")
        inputs = tuple(
            Parameter(label, role.upper() == "P", role.islower(), role == "R", defaulted=bit == "1")
            for label, role, bit in zip(labels, roles, defaults or "0" * len(roles), strict=True)
        )
        updated = "_root_." + parent_name(name) if same else ""
        self.declarations[name] = replace(prior, inputs=inputs, updated_type=updated)

    @classmethod
    def read(cls) -> Library:
        """Only modules providing extra signatures or names need their own bit."""
        result = cls()
        path = Path(__file__).with_name("std-inputs.txt")
        rows = [line.split() for line in path.read_text(encoding="utf-8").splitlines()]
        providers = sorted({row[0] for row in rows} - {"Init", "module"})
        bits = {name: 1 << i for i, name in enumerate(providers)}
        layouts: dict[str, str] = {}
        for kind, name, *columns in rows:
            if kind != "module":
                roles, _, layout = columns[1].partition("@")
                if layout:
                    layouts[name] = layout.removesuffix("=")
                    columns[1] = roles + ("=" if layout.endswith("=") else "")
                result._signature(0 if kind == "Init" else bits[kind], name, columns)
                continue
            mask = bits.get(name, 0)
            for dep in columns:
                mask |= result.modules[dep.replace(".", "/")]
            result.modules[name.replace(".", "/")] = mask
        result.builtins = attach_layouts(result.declarations, layouts)
        # The CSLib release imports Mathlib's star operation. Without
        # its export, a bare star in a type looks like a new parameter.
        # Keep this fact on the same public import graph as Std names.
        star = 1 << len(bits)
        for module in ("Mathlib/Algebra/Notation/Defs", "Mathlib/Algebra/Star/Basic", "Mathlib"):
            result.modules[module] = star
        for name in ("Star", "Star.star", "star"):
            result.providers[name] = result.symbols[name] = star
            result.declarations[name] = Declaration(False)
        return result


LIBRARY = Library.read()
BUILTINS = LIBRARY.builtins

# Extracted from the pinned toolchain at release time. No import is executed here.
STANDARD = frozenset(
    Path(__file__).with_name("std-predicates.txt").read_text(encoding="utf-8").splitlines()
)
PUBLIC_NAMES = frozenset(
    Path(__file__).with_name("public-names.txt").read_text(encoding="utf-8").splitlines()
)
PROPS = STANDARD | {
    "!",
    "decide",
    "Bool.not",
    "Option.isSome",
    "Option.isNone",
    "¬",
    "Fact",
    "Function.Injective",
    "Function.Surjective",
    "Function.Bijective",
    "IsEmpty",
    "IsEquiv",
}

INPUT_NAMES = {
    label.rpartition(".")[2] for label, decl in LIBRARY.declarations.items() if decl.inputs
}
