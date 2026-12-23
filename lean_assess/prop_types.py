"""Conservative source recognition of common proof types, without evaluating a project."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path

from .lexer import CLOSE, OPEN
from .model import Token
from .names import (
    Declaration,
    Exports,
    ImportIndex,
    OpenNames,
    canonical,
    first_component,
    parent_name,
)
from .syntax import Command, Scope

RELATIONS = {"<=", ">=", "=", "≠", "≤", "≥", "<", ">", "∈", "∉", "⊆", "∧", "∨", "↔", "∣", "∼", "≃ₚ"}
# Extracted from the pinned toolchain at release time. No import is executed here.
STANDARD = frozenset(
    Path(__file__).with_name("std-predicates.txt").read_text(encoding="utf-8").splitlines()
)
PROPS = STANDARD | {
    "∃",
    "¬",
    "Fact",
    "Function.Injective",
    "Function.Surjective",
    "Function.Bijective",
    "IsEmpty",
}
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
ARROWS = {"→", "->"}


def matching_pairs(tokens: list[Token]) -> dict[int, int]:
    stack, matches = [], {}
    for i, t in enumerate(tokens):
        if t.value in OPEN:
            stack.append(i)
        elif stack and t.value in CLOSE:
            matches[stack.pop()] = i
    return matches


def value_range(
    tokens: list[Token],
    pairs: dict[int, int],
    first: int,
    end: int,
    targets: set[str],
    data: set[int] | None = None,
) -> tuple[int, int]:
    """Peel only groups, type ascriptions and exact steps that span the whole value."""
    while end - first > 2:
        if tokens[first].value == "(" and pairs.get(first) == end - 1:
            first, end = first + 1, end - 1
        elif tokens[end - 2].value == ":" and tokens[end - 1].value in targets:
            end -= 2
        elif tokens[first].value == "by" and tokens[first + 1].value == "exact":
            if data is not None:
                data.add(first)
            first += 2
        else:
            break
    return first, end


def _outer(tokens: list[Token], pairs: dict[int, int], start: int, end: int) -> list[int]:
    indices = []
    while start < end:
        indices.append(start)
        start = pairs.get(start, start) + 1
    return indices


def _result_step(tokens: list[Token], indices: list[int], start: int) -> tuple[list[int], int]:
    cut = start
    binder = False
    for j, i in enumerate(indices):
        value = tokens[i].value
        if value in {"fun", "λ", "if", "match"} and not binder:
            # The rest belongs to a low-precedence term. A bounds test in a
            # GetElem argument, for example, does not classify the instance.
            indices = indices[: j + 1]
            break
        if value in {"∀", "forall"}:
            binder = True
        elif binder and value == ",":
            binder, cut = False, i + 1
        elif not binder and value in ARROWS:
            cut = i + 1
    return indices, cut


def _result_indices(tokens: list[Token]) -> tuple[list[int], int]:
    """Peel outer grouping and take the result after arrows and universal binders."""
    pairs = matching_pairs(tokens)
    start, end = 0, len(tokens)
    while start < end:
        if tokens[start].value == "(" and pairs.get(start) == end - 1:
            start, end = start + 1, end - 1
            continue
        indices = _outer(tokens, pairs, start, end)
        indices, cut = _result_step(tokens, indices, start)
        if cut == start:
            return indices, end
        start = cut
    return [], 0


def codomain(tokens: list[Token]) -> list[str]:
    indices, _ = _result_indices(tokens)
    return [tokens[i].value for i in indices]


def _branches(tokens: list[Token]) -> tuple[list[Token], list[Token]] | None:
    nesting = 0
    first = 0
    for i in _outer(tokens, matching_pairs(tokens), 0, len(tokens)):
        word = tokens[i].value
        if word == "if":
            nesting += 1
        elif word == "then" and nesting == 1:
            first = i + 1
        elif word == "else":
            nesting -= 1
            if not nesting and first:
                return tokens[first:i], tokens[i + 1 :]
    return None


def _match_results(tokens: list[Token]) -> list[list[Token]]:
    """Collect branch results. Several patterns can share one right-hand side."""
    first = None
    arms = []
    for i in _outer(tokens, matching_pairs(tokens), 0, len(tokens)):
        if tokens[i].value == "|":
            if first is not None:
                arms.append(tokens[first:i])
            first = None
        elif tokens[i].value == "=>" and first is None:
            first = i + 1
    if first is not None:
        arms.append(tokens[first:])
    return arms


def result_forms(tokens: list[Token], depth: int = 0) -> Iterator[tuple[list[Token], list[str]]]:
    """Inspect result arms independently, keeping conditions and pattern syntax out."""
    indices, end = _result_indices(tokens)
    tail = [tokens[i].value for i in indices]
    section = tokens[indices[0] : end] if indices else []
    if depth < 16 and tail in (["if"], ["match"]):
        arms = _branches(section) if tail == ["if"] else _match_results(section)
        if arms:
            for arm in arms:
                yield from result_forms(arm, depth + 1)
            return
    yield section, tail


def is_predicate_type(typ: list[Token]) -> bool:
    return all(tail == ["Prop"] or tail[:2] == ["Prop", "extends"] for _, tail in result_forms(typ))


def _bindings(group: list[Token]) -> Iterator[tuple[str, list[Token]]]:
    """Read shared explicit types, ignoring an optional default expression."""
    for i, token in enumerate(group):
        if token.value == ":":
            typ = group[i + 1 :]
            for j in _outer(typ, matching_pairs(typ), 0, len(typ)):
                if typ[j].value == ":=":
                    typ = typ[:j]
                    break
            for name in group[:i]:
                yield name.value, typ
            return
        if token.kind != "ident":
            return


def typed_binders(tokens: list[Token]) -> Iterator[tuple[str, list[Token]]]:
    """Keep outer binders only. A predicate inside a parameter type is not in scope."""
    pairs = matching_pairs(tokens)
    i = 0
    while i < len(tokens):
        token = tokens[i].value
        if i in pairs:
            end = pairs[i]
            if token in {"(", "{", "⦃", "["}:
                yield from _bindings(tokens[i + 1 : end])
            i = end + 1
        elif token in {"∀", "forall"} and i + 1 < len(tokens) and i + 1 not in pairs:
            j = i + 1
            while j < len(tokens) and tokens[j].value != ",":
                j = pairs.get(j, j) + 1
            yield from _bindings(tokens[i + 1 : j])
            i = j + 1
        else:
            i += 1


def prop_binders(tokens: list[Token]) -> dict[str, bool]:
    result = {}
    previous = None
    predicate = False
    for name, typ in typed_binders(tokens):
        if typ is not previous:
            predicate = is_predicate_type(typ)
            previous = typ
        result[canonical(name)] = predicate
    return result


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
    variables: dict[str, list[tuple[int, bool]]] = field(default_factory=dict)
    namespace: str = ""
    index: ImportIndex = field(default_factory=dict)
    imported: set[str] = field(default_factory=set)
    opened: OpenNames = field(default_factory=OpenNames)
    records: dict[str, Shape] = field(default_factory=dict)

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
        if cmd.kind == "variable":
            for name, predicate in prop_binders(cmd.rest).items():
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

    def _lookup(self, label: str, protected: bool = True) -> bool | None:
        if decl := self.declarations.get(label):
            return decl.predicate if protected or not decl.protected else None
        if label in PROPS:
            return True
        return False if label in DATA else None

    def resolves(self, name: str) -> bool:
        if name in self.variables:
            return self.variables[name][-1][1]
        if name.startswith("_root_."):
            return self._lookup(name[7:]) is True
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
        possible = {root}
        for label, selected in self.opened.candidates(name):
            possible.add(self._lookup(label, qualified or selected))
        return True in possible and False not in possible

    def proposition(self, tokens: list[Token], binders: dict[str, bool] | None = None) -> bool:
        return all(self._proposition_result(tail, binders) for _, tail in result_forms(tokens))

    def _proposition_result(self, tail: list[str], binders: dict[str, bool] | None) -> bool:
        if not tail or tail == ["Prop"]:
            return False
        if RELATIONS.intersection(tail):
            return True
        name = canonical(tail[0])
        if binders and name in binders:
            return binders[name]
        return self.resolves(name)
