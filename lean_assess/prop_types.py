"""Conservative source recognition of common proof types, without evaluating a project."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

from .lexer import CLOSE, OPEN
from .model import Token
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
    "UInt16",
    "UInt32",
    "USize",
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


def _outer(tokens: list[Token], pairs: dict[int, int], start: int, end: int) -> list[int]:
    indices = []
    while start < end:
        indices.append(start)
        start = pairs.get(start, start) + 1
    return indices


def codomain(tokens: list[Token]) -> list[str]:
    """Peel outer grouping and take the result after arrows and universal binders."""
    pairs = matching_pairs(tokens)
    start, end = 0, len(tokens)
    while start < end:
        if tokens[start].value == "(" and pairs.get(start) == end - 1:
            start, end = start + 1, end - 1
            continue
        indices = _outer(tokens, pairs, start, end)
        cut = start
        binder = False
        for i in indices:
            value = tokens[i].value
            if value in {"∀", "forall"}:
                binder = True
            elif binder and value == ",":
                binder, cut = False, i + 1
            elif not binder and value in ARROWS:
                cut = i + 1
        if cut == start:
            return [tokens[i].value for i in indices]
        start = cut
    return []


def prop_binders(tokens: list[Token]) -> set[str]:
    result: set[str] = set()
    for i, t in enumerate(tokens):
        if t.value == "Prop" and i >= 2 and tokens[i - 1].value == ":":
            j = i - 2
            while j >= 0 and tokens[j].kind == "ident":
                result.add(tokens[j].value)
                j -= 1
    return result


def proof_value(tokens: list[Token]) -> bool:
    start = 0
    while start < len(tokens) and tokens[start].value in {"by", "exact", "(", "show_term"}:
        start += 1
    return start < len(tokens) and tokens[start].value in PROOF_VALUES


@dataclass
class PropNames:
    """Declared predicates persist by qualified name. Section variables are scoped."""

    known: set[str] = field(default_factory=set)
    declarations: set[str] = field(default_factory=set)
    variables: dict[str, int] = field(default_factory=dict)
    namespace: str = ""

    def update(self, cmd: Command, scope: Scope) -> None:
        self.namespace = scope.namespace
        depth = len(scope.stack)
        if cmd.kind == "variable":
            for name in prop_binders(cmd.rest):
                self.variables.setdefault(name, depth)
        if cmd.kind == "end":
            self.variables = {k: v for k, v in self.variables.items() if v <= depth}

    def resolves(self, name: str) -> bool:
        if name in self.variables:
            return True
        if name.startswith("_root_."):
            label = name[7:]
            return label in self.known or (label not in self.declarations and label in PROPS)
        prefix = self.namespace
        while prefix:
            if prefix + name in self.declarations:
                return prefix + name in self.known
            j = prefix.rfind(".", 0, -1)
            prefix = prefix[: j + 1]
        return name in self.known or (name not in self.declarations and name in PROPS)

    def proposition(self, tokens: list[Token], binders: set[str] | None = None) -> bool:
        tail = codomain(tokens)
        if not tail or tail == ["Prop"]:
            return False
        if RELATIONS.intersection(tail):
            return True
        return tail[0] in (binders or ()) or self.resolves(tail[0])
