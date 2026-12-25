"""Resolve declarations, open namespaces, exported aliases and imported visibility."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field, replace
from itertools import chain
from pathlib import Path

from .identifiers import KEYWORDS, canonical, first_component, parent_name
from .lexer import BOOL_LITERALS
from .library import LIBRARY
from .names import (
    Arity,
    Declaration,
    Exports,
    ModuleNames,
    Namespaces,
    OpenNames,
    Parameters,
    Shape,
    TypeParameter,
    Variable,
)
from .operations import COMPATIBILITY, CONSTANTS, IDENTITIES, PARTIAL
from .syntax import Command
from .visibility import ImportIndex, Visible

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
}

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
    "Char": Shape((("val", False), ("isValidChar_val", True))),
    "Fin": Shape((("val", False), ("isLt", True)), ("n",)),
    "String": Shape((("toByteArray", False), ("isValidUTF8", True)), constructor="ofByteArray"),
    "Subtype": Shape((("val", False), ("property", True)), ("α", "p")),
}

# Ordinary type arguments of the primitive data names above. For example
# Subtype takes the property explicitly and infers the carrier.
DATA_INPUTS = dict.fromkeys(DATA, 0)
DATA_INPUTS.update(
    dict.fromkeys(("Array", "Decidable", "Fin", "IO", "Inhabited", "List", "Option", "Subtype"), 1)
)
DATA_INPUTS.update(dict.fromkeys(("EIO", "Except", "Prod", "PProd", "PSum", "Vector"), 2))
# In iterator methods, Total names an enclosing structure. Std.Total
# is the homogeneous relation class and would erase iterator values.
DATA_INPUTS.update({"Std.Iter.Total": 1, "Std.IterM.Total": 2})
PRIMITIVES = {
    name: Declaration(
        False,
        builtin_bool=name == "Bool",
        shape=BUILTINS.get(name),
        arity=Arity(n, n),
        proposition_input=name == "Decidable",
        polymorphic_product=name == "PProd",
        data_family=name in DATA,
    )
    for name, n in DATA_INPUTS.items()
}
STANDARD_SPACES = Namespaces()
for _name in STANDARD | LIBRARY.declarations.keys() | CONSTANTS.keys():
    STANDARD_SPACES.add(parent_name(_name))
INPUT_NAMES = {
    label.rpartition(".")[2] for label, decl in LIBRARY.declarations.items() if decl.inputs
}


def _select(possible: set[Declaration], supplied: int | None) -> Declaration:
    """Resolve names shared by an opened data type and a local predicate."""
    if supplied is not None and len(possible) > 1:
        possible = {d for d in possible if d.arity is None or d.arity.accepts(supplied)}
    if len(possible) == 1:
        return possible.pop()
    return Declaration(bool(possible) and all(d.predicate for d in possible))


@dataclass
class Resolution:
    """Declared predicates persist by qualified name. Section variables are scoped."""

    names: ModuleNames = field(default_factory=ModuleNames)
    exporting: bool = False
    variables: dict[str, list[Variable]] = field(default_factory=dict)
    namespace: str = ""
    index: ImportIndex = field(default_factory=ImportIndex)
    imported: Visible = field(default_factory=Visible)
    opened: OpenNames = field(default_factory=OpenNames)
    recursive: dict[str, Parameters] = field(default_factory=dict)

    def import_module(self, module: str, public: bool, include_private: bool) -> None:
        if source := self.index.modules.get(module):
            self.imported.include(source, public, include_private)
        else:
            self.imported.library_import(module, public)

    @property
    def _library(self) -> int:
        return self.imported.public_library if self.exporting else self.imported.internal_library

    def _namespace_exists(self, name: str) -> bool:
        return (
            STANDARD_SPACES.contains(name)
            or self.names.namespaces.contains(name)
            or self.index.namespaces.contains(name, self.imported.internal)
        )

    def _lexical_namespace(self, name: str) -> str | None:
        prefix = canonical(self.namespace.removesuffix("."))
        while True:
            relative = prefix + "." + name if prefix else name
            if self._namespace_exists(relative):
                return relative
            if not prefix:
                return None
            prefix = parent_name(prefix)

    def open_targets(self, name: str) -> list[str]:
        """Resolve a namespace in its lexical parent and earlier simple opens."""
        if len(name) > 2048:
            raise ValueError("Namespace identifier exceeds 2,048 characters")
        if name.startswith("_root_."):
            return [name[7:]]
        relative = self._lexical_namespace(name)
        found = {relative} if relative else set()
        for entry in (*self.opened.active, *self.opened.current):
            if (
                entry.selected is None
                and (target := entry.target(name))
                and self._namespace_exists(target)
            ):
                found.add(target)
        if any(len(prefix) > 2048 for prefix in found):
            raise ValueError("Resolved namespace identifier exceeds 2,048 characters")
        return sorted(found or {name})

    def _visible(self, name: str) -> Declaration | None:
        if self.exporting:
            return self.names.public.get(name) or self.index.find(name, self.imported.public)
        return self.names.internal.get(name) or self.index.find(name, self.imported.internal)

    def _direct(self, label: str) -> Declaration | None:
        if decl := self._visible(label):
            # A scan of the library itself includes the original declaration.
            return replace(decl, operation=label) if label in IDENTITIES else decl
        if label in CONSTANTS:
            return Declaration(False, operation=label)
        if label in PRIMITIVES:
            return PRIMITIVES[label]
        if label in BOOL_LITERALS:
            # Init.Prelude exports both constructors. Keep their existing
            # proposition classification independent of reference tracking.
            return Declaration(True, operation="Bool." + label.rpartition(".")[2])
        if label in PROPS:
            return Declaration(True)
        if label == "Trans":
            # Init.Prelude uses Sort (imax a b c u v w). The target
            # relation, not the input relations, determines proof status.
            target = TypeParameter("t", ("r", "s"), ("α", "β", "γ", "r", "s"), relation=True)
            return Declaration(False, parameter=target)
        if label == "id":
            return Declaration(False, parameter=TypeParameter("α", None, ()), operation=label)
        return LIBRARY.find(label, self._library)

    def _link_name(self, name: str, protected: bool = True) -> bool:
        if decl := self._visible(name):
            return protected or not decl.protected
        return LIBRARY.symbol(name, self._library, protected)

    def link_targets(self, name: str) -> set[str]:
        """A nearer imported name can disprove a same-file match."""
        if name.startswith("_root_."):
            return {name[7:]}
        prefix = canonical(self.namespace.removesuffix("."))
        while prefix:
            target = prefix + "." + name
            if self._link_name(target):
                return {target}
            prefix = parent_name(prefix)
        qualified = first_component(name) != name
        matches = {name} if self._link_name(name) else set()
        if qualified and matches:
            return matches
        for key, selected in self.opened.candidates(name):
            if self._link_name(key, selected or qualified):
                matches.add(key)
        return matches

    def _known_type(self, name: str) -> bool:
        return bool(self._visible(name)) or LIBRARY.receiver(name, self._library)

    def nominal(self, name: str) -> str:
        """Keep an unambiguously declared receiver type in its defining scope."""
        if name.startswith("_root_.") or name in self.variables:
            return name
        prefix = canonical(self.namespace.removesuffix("."))
        while prefix:
            relative = prefix + "." + name
            if self._known_type(relative):
                return "_root_." + relative
            prefix = parent_name(prefix)
        if self._known_type(name) or name in PRIMITIVES:
            return "_root_." + name
        opened = {n for n, _ in self.opened.candidates(name) if self._known_type(n)}
        return "_root_." + opened.pop() if len(opened) == 1 else name

    def auto_type(self, name: str) -> bool:
        """Lean may bind an unresolved atomic name as an implicit parameter."""
        if not name or not name[0].isalpha() or "." in name or name in KEYWORDS:
            return False
        if name in PUBLIC_NAMES or self._find(name, None) is not None:
            return False
        return not name[0].isupper() or not self._library_type(name)

    def requirements(self, label: str) -> tuple[tuple[str, int], ...]:
        return self._resolve(canonical(label)).class_slots

    def _library_type(self, name: str) -> bool:
        """A short name like Slice can refer to String.Slice within its namespace."""
        prefix = canonical(self.namespace.removesuffix("."))
        while prefix:
            if prefix + "." + name in PUBLIC_NAMES:
                return True
            prefix = parent_name(prefix)
        return any(target in PUBLIC_NAMES for target, _ in self.opened.candidates(name))

    def _project(self, receiver: Declaration, path: str) -> Declaration:
        return self._projection(receiver, path) or Declaration(False)

    def _projection(self, receiver: Declaration, path: str) -> Declaration | None:
        for _ in range(12):
            if not receiver.receiver_type:
                break
            part = first_component(path)
            member = self._find(receiver.receiver_type + "." + part, None)
            if member is None:
                break
            receiver = member
            if part == path:
                return receiver
            path = path[len(part) + 1 :]
        return None

    def call(self, name: str, local: Exports) -> Parameters:
        """Resolve a declaration or a method on a binder of known type."""
        if name in local:
            return ()
        if name in self.recursive:
            return self.recursive[name]
        if not self.may_have_inputs(name):
            return ()
        return self._call_inputs(name, local)

    def _call_inputs(self, name: str, local: Exports) -> Parameters:
        first = first_component(name)
        receiver = local.get(first)
        if not receiver and first in self.variables:
            receiver = self.variables[first][-1].declaration
        if receiver is None:
            if decl := self._find(name, None):
                return decl.inputs
            # A named, explicitly typed value may supply the receiver.
            # A function returning that type still needs its own inputs.
            if value := self._named_value(name):
                return self.method(value, name[len(parent_name(name)) + 1 :])
            return ()
        if not receiver.receiver_type or first == name:
            return ()
        return self.method(receiver, name[len(first) + 1 :])

    def method(self, receiver: Declaration, path: str) -> Parameters:
        """Apply a receiver in the position recorded on the method."""
        params = self._project(receiver, path).inputs
        if not any(p.receiver for p in params):
            return ()
        return tuple(p for p in params if not p.receiver)

    def may_have_inputs(self, name: str) -> bool:
        """Cheap candidate filter. Visibility and ambiguity still require lookup."""
        part = name.rpartition(".")[2]
        if part in INPUT_NAMES or part in self.names.inputs or part in self.index.inputs:
            return True
        return any(
            o.selected and name in o.selected for o in (*self.opened.active, *self.opened.current)
        )

    def _resolve(self, name: str, supplied: int | None = None) -> Declaration:
        return self._find(name, supplied) or Declaration(False)

    def field_operation(self, receiver: Declaration, name: str) -> str:
        """Honor project fields, including ones with conventional accessor names."""
        if member := self._projection(receiver, name):
            return member.operation
        part = name.rpartition(".")[2]
        return part if part in PARTIAL else ""

    def _named_value(self, name: str) -> Declaration | None:
        owner = parent_name(name)
        if owner and (value := self._find(owner, None)) and value.arity == Arity(0, 0):
            return value
        return None

    def operation(self, name: str, local: Exports | None = None) -> str:
        """Distinguish a selected constant from a nearer definition or ambiguity."""
        if name in self.recursive:
            return ""
        first = first_component(name)
        receiver = local.get(first) if local else None
        if not receiver and first in self.variables:
            receiver = self.variables[first][-1].declaration
        if receiver and name != first:
            return self.field_operation(receiver, name[len(first) + 1 :])
        if decl := self._find(name, None):
            return decl.operation
        if value := self._named_value(name):
            return self.field_operation(value, name[len(parent_name(name)) + 1 :])
        direct = name.removeprefix("_root_.")
        if direct in COMPATIBILITY:
            return direct
        # A conventional partial accessor remains a medium-confidence
        # source observation when no overriding definition is visible.
        part = name.rpartition(".")[2]
        return part if part in PARTIAL else ""

    def _find(self, name: str, supplied: int | None) -> Declaration | None:
        if name in self.variables:
            return self.variables[name][-1].declaration
        if name.startswith("_root_."):
            return self._lookup(name[7:])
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
        return self._opened_result(name, root, qualified, supplied)

    def _opened_result(
        self, name: str, root: Declaration | None, qualified: bool, supplied: int | None
    ) -> Declaration | None:
        possible = {root} if root else set()
        for label, selected in self.opened.candidates(name):
            if decl := self._lookup(label, qualified or selected):
                possible.add(decl)
        return _select(possible, supplied) if possible else None

    def standard_conditional(self, name: str) -> bool:
        """A namespace, open alias or variable can introduce a different ite."""
        if name.startswith("_root_."):
            return name[7:] in {"ite", "dite"}
        return name in {"ite", "dite"} and self._find(name, None) is None

    def _lookup(self, label: str, protected: bool = True) -> Declaration | None:
        decl = self._direct(label)
        if decl is None and (label in self.names.aliases or label in self.index.aliases):
            decl = self._alias(label)
        if decl is not None and decl.protected and not protected:
            return None
        return decl

    def _bindings(self, label: str) -> Iterator[str]:
        # Alias visibility does not grant access to its underlying definition.
        # Store the target name and look it up at the point of use.
        mask = self.imported.public if self.exporting else self.imported.internal
        local = self.names.aliases.get(label, ())
        return chain(local, self.index.exports(label, mask))

    def _alias(self, label: str) -> Declaration | None:
        result = None
        for i, target in enumerate(self._bindings(label)):
            if i >= 128:
                return Declaration(False)
            if decl := self._direct(target):
                if result is not None and decl != result:
                    return Declaration(False)
                result = decl
        return result

    def _target(self, origins: list[str], name: str) -> str | None:
        """Flatten exports at definition time. Never follow unbounded alias chains."""
        result = None
        for prefix in origins:
            label = prefix + "." + name
            bindings = (label,) if self._direct(label) else self._bindings(label)
            for i, target in enumerate(bindings):
                if i >= 128:
                    return None
                if self._direct(target):
                    if result and result != target:
                        return None
                    result = target
        return result

    def export(self, cmd: Command) -> None:
        words = cmd.rest
        if len(words) < 4 or words[1].value != "(" or words[-1].value != ")":
            return
        origin = canonical(words[0].value)
        origins = self.open_targets(origin)
        pending = []
        for token in words[2:-1]:
            name = canonical(token.value)
            if token.kind != "ident" or len(name) + len(origin) > 2048:
                continue
            if target := self._target(origins, name):
                pending.append((canonical(self.namespace) + name, target))
        for label, target in pending:
            self.names.aliases.setdefault(label, set()).add(target)
            self.names.namespaces.add(parent_name(label))
