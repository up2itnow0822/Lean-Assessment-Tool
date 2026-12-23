"""Conservative source recognition of common proof types, without evaluating a project."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from pathlib import Path

from .identifiers import canonical, first_component, parent_name
from .lexer import BOOL_LITERALS
from .model import Token
from .names import (
    Declaration,
    Exports,
    ModuleNames,
    OpenNames,
    Record,
    Shape,
    TypeParameter,
)
from .notation import Judgments
from .specialization import declared_result, specialized, type_argument
from .syntax import LOCAL_BINDINGS, VALUES, Command, Scope, outer_indices
from .type_terms import (
    applied_lambda,
    codomain,
    hoare_triple,
    is_predicate_type,
    let_parts,
    matching_pairs,
    projection_name,
    result_forms,
    typed_binders,
)
from .visibility import ImportIndex, Visible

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


def _receiver(decl: Declaration, typ: list[Token]) -> Declaration:
    """Remember a nominal return type for a later field or method lookup."""
    if typ and not decl.predicate and (result := codomain(typ)):
        return replace(decl, receiver_type=canonical(result[0]))
    return decl


def _standard_bool(cmd: Command, name: str, body: int) -> bool:
    """Do not let the definition of Bool itself suppress the built-in coercion."""
    if name != "Bool" or cmd.kind != "inductive":
        return False
    return [t.value for t in cmd.tokens[body:]] == [
        "|",
        "false",
        ":",
        "Bool",
        "|",
        "true",
        ":",
        "Bool",
    ]


BUILTINS = {
    "Fin": Shape((("val", False), ("isLt", True)), 1),
    "Subtype": Shape((("val", False), ("property", True)), 2),
}


@dataclass
class PropNames:
    """Declared predicates persist by qualified name. Section variables are scoped."""

    names: ModuleNames = field(default_factory=ModuleNames)
    exporting: bool = False
    variables: dict[str, list[tuple[int, Declaration]]] = field(default_factory=dict)
    namespace: str = ""
    index: ImportIndex = field(default_factory=ImportIndex)
    imported: Visible = field(default_factory=Visible)
    opened: OpenNames = field(default_factory=OpenNames)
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

    def binding(
        self, typ: list[Token], binders: Exports, header: list[Token] | None = None
    ) -> Declaration:
        """Remember a simple nominal type for later dot notation."""
        return _receiver(self._declared(typ, header, binders=binders), typ)

    def binders(self, tokens: list[Token], outer: Exports | None = None) -> Exports:
        result = dict(outer or {})
        previous = None
        predicate = Declaration(False)
        for name, typ in typed_binders(tokens):
            if typ is not previous:
                predicate = self.binding(typ, result)
                previous = typ
            result[canonical(name)] = predicate
        return result

    def shape(self, name: str) -> Shape | None:
        return self._resolve(canonical(name)).shape

    def update(self, cmd: Command, scope: Scope) -> None:
        self.namespace = scope.namespace
        self.exporting = scope.exported_signature(cmd)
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

    def import_module(self, module: str, public: bool, include_private: bool) -> None:
        if source := self.index.modules.get(module):
            self.imported.include(source, public, include_private)

    def _visible(self, name: str) -> Declaration | None:
        if self.exporting:
            return self.names.public.get(name) or self.index.find(name, self.imported.public)
        return self.names.internal.get(name) or self.index.find(name, self.imported.internal)

    def _lookup(self, label: str, protected: bool = True) -> Declaration | None:
        if decl := self._visible(label):
            return decl if protected or not decl.protected else None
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

    def register(
        self,
        cmd: Command,
        scope: Scope,
        typ: list[Token],
        body: int,
        record: Record,
    ) -> None:
        protected = "protected" in cmd.modifiers
        header = cmd.header(typ, body)
        decl = (
            Declaration(True, protected)
            if record.inferred
            else self._declared(typ, header, protected)
        )
        if not typ and cmd.kind in VALUES and body < len(cmd.tokens):
            # Only infer a named declaration from an expression that itself
            # denotes a proposition. A tactic or a proof witness is insufficient.
            rhs = cmd.tokens[body:]
            if rhs[0].value not in {"by", "do", "|"} and self.proposition(
                rhs, self.binders(header)
            ):
                decl = Declaration(True, protected)
        name = canonical(scope.name(cmd))
        if cmd.kind in VALUES and "." in name:
            decl = _receiver(decl, typ)
        if _standard_bool(cmd, name, body):
            decl = replace(decl, builtin_bool=True)
        if record.shape:
            decl = replace(decl, shape=record.shape)
        self.names.register(name, decl, record.projections, scope.exposed(cmd))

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
            if tail[1:2] == ["."]:
                return self._method_result(section, binders)
            return self._local(section, binders, depth)
        return self._application(section, tail, binders, depth)

    def _method_result(self, section: list[Token], binders: Exports | None) -> bool:
        """Recognize (f x).test when both the result type and the method are known."""
        end = matching_pairs(section).get(0, len(section))
        if end < 2 or end + 2 >= len(section) or section[1].kind != "ident":
            return False
        receiver = self._head(projection_name(section[1:end]), binders)
        field = projection_name(section[end + 2 :])
        return self._project(receiver, field).predicate

    def _project(self, receiver: Declaration, path: str) -> Declaration:
        for _ in range(12):
            if not receiver.receiver_type:
                break
            part = first_component(path)
            receiver = self._resolve(receiver.receiver_type + "." + part)
            if part == path:
                return receiver
            path = path[len(part) + 1 :]
        return Declaration(False)

    def _head(self, name: str, binders: Exports | None) -> Declaration:
        if binders and name in binders:
            return binders[name]
        first = first_component(name)
        if first != name:
            source = binders.get(first) if binders else None
            if not source and first in self.variables:
                source = self.variables[first][-1][1]
            if source and source.receiver_type:
                return self._project(source, name[len(first) + 1 :])
        return self._resolve(name)

    def _target_relation(self, arg: list[Token], binders: Exports | None, depth: int) -> bool:
        if not arg:
            return False
        for i in outer_indices(arg):
            if arg[i].value == ":":
                return is_predicate_type(arg[i + 1 :])
            if arg[i].value == "=>" and arg[0].value in {"fun", "λ"}:
                return self.proposition(arg[i + 1 :], binders, depth + 1)
        return self.proposition(arg, binders, depth + 1)

    def _application(
        self, section: list[Token], tail: list[str], binders: Exports | None, depth: int
    ) -> bool:
        if tail[-2:] in ([":", "_root_.Bool"], [":", "Prop"]):
            return True
        if tail[-2:] == [":", "Bool"]:
            return self._bool_visible(binders)
        name = projection_name(section[1:] if tail[0] == "@" and len(tail) > 1 else section)
        decl = self._head(name, binders)
        if decl.parameter is None:
            return decl.predicate
        if decl.parameter.relation:
            arg = type_argument(section, decl.parameter)
            return self._target_relation(arg, binders, depth)
        return specialized(section, decl.parameter, self._bool_visible(binders))
