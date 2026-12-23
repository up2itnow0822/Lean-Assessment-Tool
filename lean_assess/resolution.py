"""Resolve declarations, open namespaces, exported aliases and imported visibility."""

from __future__ import annotations

from dataclasses import dataclass, field
from itertools import chain
from pathlib import Path

from .identifiers import canonical, first_component, parent_name
from .lexer import BOOL_LITERALS
from .names import Declaration, ModuleNames, Namespaces, OpenNames, Shape, TypeParameter
from .syntax import Command
from .visibility import ImportIndex, Visible

# Extracted from the pinned toolchain at release time. No import is executed here.
STANDARD = frozenset(
    Path(__file__).with_name("std-predicates.txt").read_text(encoding="utf-8").splitlines()
)
PROPS = (
    STANDARD
    | BOOL_LITERALS
    | {
        "!",
        "decide",
        "Bool.not",
        "Option.isSome",
        "Option.isNone",
        "∃",
        "¬",
        "Fact",
        "Function.Injective",
        "Function.Surjective",
        "Function.Bijective",
        "IsEmpty",
    }
)

DATA = {
    "Nat",
    "Int",
    "String",
    "Char",
    "Bool",
    "Float",
    "Float32",
    "UInt16",
    "USize",
    "Int8",
    "Int16",
    "Int32",
    "Int64",
    "ISize",
    "Unit",
    "List",
    "Array",
    "Option",
    "Fin",
    "IO",
    "EIO",
    "Except",
    "Decidable",
    "Inhabited",
    "Type",
    "Prop",
    "Sort",
    "UInt64",
    "Subtype",
    "Prod",
    "Vector",
    "UInt8",
    "UInt32",
    "Rat",
}


BUILTINS = {
    "Fin": Shape((("val", False), ("isLt", True)), 1),
    "Subtype": Shape((("val", False), ("property", True)), 2),
}
STANDARD_SPACES = Namespaces()
for _name in STANDARD:
    STANDARD_SPACES.add(parent_name(_name))


@dataclass
class Resolution:
    """Declared predicates persist by qualified name. Section variables are scoped."""

    names: ModuleNames = field(default_factory=ModuleNames)
    exporting: bool = False
    variables: dict[str, list[tuple[int, Declaration]]] = field(default_factory=dict)
    namespace: str = ""
    index: ImportIndex = field(default_factory=ImportIndex)
    imported: Visible = field(default_factory=Visible)
    opened: OpenNames = field(default_factory=OpenNames)

    def import_module(self, module: str, public: bool, include_private: bool) -> None:
        if source := self.index.modules.get(module):
            self.imported.include(source, public, include_private)

    def _namespace_exists(self, name: str) -> bool:
        return (
            STANDARD_SPACES.contains(name)
            or self.names.namespaces.contains(name)
            or self.index.namespaces.contains(name, self.imported.internal)
        )

    def open_targets(self, name: str) -> list[str]:
        """Resolve a namespace in its lexical parent and earlier simple opens."""
        if name.startswith("_root_."):
            return [name[7:]]
        found = set()
        prefix = canonical(self.namespace.removesuffix("."))
        while True:
            relative = prefix + "." + name if prefix else name
            if self._namespace_exists(relative):
                found.add(relative)
                break
            if not prefix:
                break
            prefix = parent_name(prefix)
        for entry in (*self.opened.active, *self.opened.current):
            if (
                entry.selected is None
                and (target := entry.target(name))
                and self._namespace_exists(target)
            ):
                found.add(target)
        return sorted(found or {name})

    def _visible(self, name: str) -> Declaration | None:
        if self.exporting:
            return self.names.public.get(name) or self.index.find(name, self.imported.public)
        return self.names.internal.get(name) or self.index.find(name, self.imported.internal)

    def _direct(self, label: str) -> Declaration | None:
        if decl := self._visible(label):
            return decl
        if label in BUILTINS:
            return Declaration(False, shape=BUILTINS[label])
        if label == "Bool":
            return Declaration(False, builtin_bool=True)
        if label in PROPS:
            return Declaration(True)
        if label == "Trans":
            # Init.Prelude uses Sort (imax a b c u v w). The target
            # relation, not the input relations, determines proof status.
            target = TypeParameter("t", ("r", "s"), ("α", "β", "γ", "r", "s"), relation=True)
            return Declaration(False, parameter=target)
        if label == "id":
            return Declaration(False, parameter=TypeParameter("α", None, ()))
        return Declaration(False) if label in DATA else None

    def _resolve(self, name: str) -> Declaration:
        if name in self.variables:
            return self.variables[name][-1][1]
        if name.startswith("_root_."):
            return self._lookup(name[7:]) or Declaration(False)
        qualified = first_component(name) != name
        prefix = canonical(self.namespace.removesuffix("."))
        while prefix:
            decision = self._lookup(prefix + "." + name, qualified)
            if decision is not None:
                return decision
            prefix = parent_name(prefix)
        root = self._lookup(name)
        if qualified and root is not None:
            return root
        return self._opened_result(name, root, qualified)

    def _opened_result(self, name: str, root: Declaration | None, qualified: bool) -> Declaration:
        possible = {root} if root else set()
        for label, selected in self.opened.candidates(name):
            if decl := self._lookup(label, qualified or selected):
                possible.add(decl)
        if len(possible) == 1:
            return possible.pop()
        return Declaration(bool(possible) and all(d.predicate for d in possible))

    def resolves(self, name: str) -> bool:
        return self._resolve(canonical(name)).predicate

    def _lookup(self, label: str, protected: bool = True) -> Declaration | None:
        decl = self._direct(label)
        if decl is None and (label in self.names.aliases or label in self.index.aliases):
            decl = self._alias(label)
        if decl is not None and decl.protected and not protected:
            return None
        return decl

    def _alias(self, label: str) -> Declaration | None:
        # Alias visibility does not grant access to its underlying definition.
        # Store the target name and look it up at the point of use.
        mask = self.imported.public if self.exporting else self.imported.internal
        local = self.names.aliases.get(label, ())
        result = None
        for i, target in enumerate(chain(local, self.index.exports(label, mask))):
            if i >= 128:
                return Declaration(False)
            if decl := self._direct(target):
                if result is not None and decl != result:
                    return Declaration(False)
                result = decl
        return result

    def _target(self, label: str) -> str | None:
        if label.startswith("_root_."):
            root = label[7:]
            return root if self._direct(root) else None
        prefix = canonical(self.namespace.removesuffix("."))
        while prefix:
            name = prefix + "." + label
            if self._direct(name):
                return name
            prefix = parent_name(prefix)
        return label if self._direct(label) else None

    def export(self, cmd: Command) -> None:
        words = cmd.rest
        if len(words) < 4 or words[1].value != "(" or words[-1].value != ")":
            return
        origin = canonical(words[0].value)
        for token in words[2:-1]:
            name = canonical(token.value)
            if token.kind != "ident" or len(name) + len(origin) > 2048:
                continue
            if target := self._target(origin + "." + name):
                label = canonical(self.namespace) + name
                self.names.aliases.setdefault(label, set()).add(target)
                self.names.namespaces.add(parent_name(label))
