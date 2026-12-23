"""Conservative source recognition of common proof types, without evaluating a project."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

from .lexer import BOOL_LITERALS
from .model import Token
from .names import (
    Declaration,
    Exports,
    ImportIndex,
    OpenNames,
    TypeParameter,
    canonical,
    first_component,
    parent_name,
)
from .notation import Judgments
from .specialization import declared_result, specialized
from .syntax import LOCAL_BINDINGS, VALUES, Command, Scope
from .type_terms import (
    applied_lambda,
    hoare_triple,
    let_parts,
    result_forms,
    typed_binders,
)

RELATIONS = {"<=", ">=", "=", "≠", "≤", "≥", "<", ">", "∈", "∉", "⊆", "∧", "∨", "↔", "∣", "∼", "≃ₚ"}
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
        "∃",
        "¬",
        "Fact",
        "Function.Injective",
        "Function.Surjective",
        "Function.Bijective",
        "IsEmpty",
    }
)
PROOF_VALUES = {"rfl", "trivial", "True.intro", "Eq.refl", "And.intro", "Or.inl", "Or.inr"}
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


def proof_value(tokens: list[Token]) -> bool:
    start = 0
    while start < len(tokens) and tokens[start].value in {"by", "exact", "(", "show_term"}:
        start += 1
    return start < len(tokens) and tokens[start].value in PROOF_VALUES


@dataclass(frozen=True)
class Shape:
    fields: tuple[tuple[str, bool], ...]
    implicits: int = 0


BUILTINS = {
    "Fin": Shape((("val", False), ("isLt", True)), 1),
    "Subtype": Shape((("val", False), ("property", True)), 2),
}


@dataclass
class PropNames:
    """Declared predicates persist by qualified name. Section variables are scoped."""

    declarations: Exports = field(default_factory=dict)
    variables: dict[str, list[tuple[int, Declaration]]] = field(default_factory=dict)
    namespace: str = ""
    index: ImportIndex = field(default_factory=dict)
    imported: set[str] = field(default_factory=set)
    opened: OpenNames = field(default_factory=OpenNames)
    records: dict[str, Shape] = field(default_factory=dict)
    notation: Judgments = field(default_factory=Judgments)

    def _bool_visible(self, binders: Exports | None = None) -> bool:
        if binders and "Bool" in binders:
            return False
        return self._resolve("Bool").builtin_bool

    def _declared(
        self,
        typ: list[Token],
        header: list[Token] | None = None,
        protected: bool = False,
        binders: Exports | None = None,
    ) -> Declaration:
        visible = not any(t.value == "Bool" for t in typ) or self._bool_visible(binders)
        return declared_result(typ, header, protected, builtin_bool=visible)

    def binders(self, tokens: list[Token]) -> Exports:
        result = {}
        previous = None
        predicate = Declaration(False)
        for name, typ in typed_binders(tokens):
            if typ is not previous:
                predicate = self._declared(typ, binders=result)
                previous = typ
            result[canonical(name)] = predicate
        return result

    def shape(self, name: str) -> Shape | None:
        if name.startswith("_root_."):
            name = name[7:]
        else:
            prefix = self.namespace
            while prefix:
                if prefix + name in self.records:
                    return self.records[prefix + name]
                prefix = prefix[: prefix.rfind(".", 0, -1) + 1]
        if canonical(name) in self.declarations:
            return self.records.get(name)
        return BUILTINS.get(name)

    def update(self, cmd: Command, scope: Scope) -> None:
        self.namespace = scope.namespace
        depth = len(scope.stack)
        self.opened.update(cmd, depth)
        self.notation.update(cmd, scope, self.opened, self.resolves)
        if cmd.kind == "variable":
            for name, predicate in self.binders(cmd.rest).items():
                self.variables.setdefault(name, []).append((depth, predicate))
        if cmd.kind == "end":
            for bindings in self.variables.values():
                while bindings and bindings[-1][0] > depth:
                    bindings.pop()
            self.variables = {k: v for k, v in self.variables.items() if v}

    def import_module(self, module: str) -> None:
        if module in self.imported:
            return
        self.imported.add(module)
        for name, decl in self.index.get(module, {}).items():
            previous = self.declarations.setdefault(name, decl)
            if previous != decl:
                # Conflicting exports cannot establish a proof, regardless of import order.
                self.declarations[name] = Declaration(False, False)

    def _lookup(self, label: str, protected: bool = True) -> Declaration | None:
        if decl := self.declarations.get(label):
            return decl if protected or not decl.protected else None
        if label == "Bool":
            return Declaration(False, builtin_bool=True)
        if label in PROPS:
            return Declaration(True)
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

    def register(
        self, cmd: Command, scope: Scope, typ: list[Token], body: int, *, infer: bool = True
    ) -> None:
        protected = "protected" in cmd.modifiers
        header = cmd.header(typ, body)
        decl = self._declared(typ, header, protected)
        if infer and not typ and cmd.kind in VALUES and body < len(cmd.tokens):
            # Only infer a named declaration from an expression that itself
            # denotes a proposition. A tactic or a proof witness is insufficient.
            rhs = cmd.tokens[body:]
            if rhs[0].value not in {"by", "do", "|"} and self.proposition(
                rhs, self.binders(header)
            ):
                decl = Declaration(True, protected)
        self.declarations[canonical(scope.name(cmd))] = decl

    def proposition(
        self, tokens: list[Token], binders: Exports | None = None, depth: int = 0
    ) -> bool:
        if not tokens or depth > 16:
            return False
        return all(
            self._proposition_result(section, tail, binders, depth)
            for section, tail in result_forms(tokens)
        )

    def _local(self, section: list[Token], binders: Exports | None, depth: int) -> bool:
        parts = applied_lambda(section) if section[0].value == "(" else let_parts(section)
        if parts is None:
            return False
        name, header, typ, value, body = parts
        if not name:
            return self.proposition(body, binders, depth + 1)
        declaration = (
            self._declared(typ, header, binders=binders)
            if typ
            else Declaration(self.proposition(value, binders, depth + 1))
        )
        inner = (binders or {}).copy()
        inner[name] = declaration
        return self.proposition(body, inner, depth + 1)

    def _proposition_result(
        self, section: list[Token], tail: list[str], binders: Exports | None, depth: int
    ) -> bool:
        if not tail or tail == ["Prop"]:
            return False
        if hoare_triple(section):
            return True
        if tail[0] in LOCAL_BINDINGS:
            return self._local(section, binders, depth)
        relations = RELATIONS.intersection(tail)
        if "=>" not in tail:
            relations.update({"==", "!=", "&&", "||"}.intersection(tail))
        decision = self.notation.classify(section, tail, relations)
        if decision is not None:
            return decision
        if relations:
            return True
        if tail[0] == "(":
            return self._local(section, binders, depth)
        return self._application(section, tail, binders)

    def _application(self, section: list[Token], tail: list[str], binders: Exports | None) -> bool:
        if tail[-2:] in ([":", "_root_.Bool"], [":", "Prop"]):
            return True
        if tail[-2:] == [":", "Bool"]:
            return self._bool_visible(binders)
        name = canonical(tail[1] if tail[0] == "@" and len(tail) > 1 else tail[0])
        decl = binders[name] if binders and name in binders else self._resolve(name)
        return decl.predicate or (
            decl.parameter is not None
            and specialized(section, decl.parameter, self._bool_visible(binders))
        )
