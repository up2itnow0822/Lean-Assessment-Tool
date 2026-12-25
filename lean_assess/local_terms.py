"""Bound local terms and classify untyped hypothesis initializers."""

from __future__ import annotations

from .identifiers import canonical
from .lexer import CLOSE, OPEN
from .model import Token
from .names import Exports
from .resolution import DATA
from .syntax import outer_indices
from .value_scope import ValueScope

PROOF_VALUES = {"rfl", "trivial", "True.intro", "Eq.refl", "And.intro", "Or.inl", "Or.inr"}


def proof_head(tokens: list[Token]) -> int | None:
    start = 0
    while start < len(tokens) and tokens[start].value in {"by", "exact", "(", "show_term"}:
        start += 1
    if start >= len(tokens) or tokens[start].kind != "ident":
        return None
    name = canonical(tokens[start].value).removeprefix("_root_.")
    return start if name in PROOF_VALUES else None


def proof_value(tokens: list[Token], scope: ValueScope, local: Exports) -> bool:
    """A proof piped into another computation is only its input."""
    start = proof_head(tokens)
    if start is None or not scope.proof_constant(canonical(tokens[start].value), local):
        return False
    return not any(tokens[i].value in {"|>", "▸", ","} for i in outer_indices(tokens, start))


def _indent(tokens: list[Token], i: int, local: bool, binding: Token | None) -> int:
    if not local and i + 1 < len(tokens) and tokens[i + 1].line > tokens[i].line:
        return tokens[i + 1].column - 1
    return (binding or tokens[i]).column


def term_end(
    tokens: list[Token], i: int, *, local: bool = False, binding: Token | None = None
) -> int:
    """Exclusive token boundary of an indented term or local hypothesis."""
    base = tokens[i]
    depth = 0
    # In a local unbraced proof, tactic punctuation belongs to the proof.
    # A dedent to the binding can resume the surrounding computation.
    ends = set(CLOSE)
    if not binding:
        ends.add(",")
    if local:
        ends.add(";")
    indent = _indent(tokens, i, local, binding)
    for j in range(i + 1, len(tokens)):
        t = tokens[j]
        if not depth and (t.value in ends or (t.line > base.line and t.column <= indent)):
            return j
        depth += int(t.value in OPEN) - int(t.value in CLOSE)
    return len(tokens)


def binding_separator(tokens: list[Token], i: int) -> int | None:
    # Bound header work even for adversarial, unfinished "let" chains.
    head = tokens[i + 1 : i + 97]
    # Local recursion can give equations directly after a return type.
    stops = {":=", "|"} if head and head[0].value == "rec" else {":="}
    k = next((j for j in outer_indices(head) if head[j].value in stops), None)
    # A monadic bind ends its own header. A later assignment or field
    # in the do block cannot supply the value of this let.
    if k is None or any(
        head[j].value in {"let", "have", ";", "←", "<-"} for j in outer_indices(head[:k])
    ):
        return None
    return i + k + 1


def _annotated_data(values: list[Token]) -> bool:
    for i, t in enumerate(values[:32]):
        if t.value == ":" and i + 1 < len(values) and values[i + 1].value in DATA:
            return True
        if t.kind in {"number", "literal"}:
            return True
    return False


def uncertain_hypothesis(keyword: str, rhs: list[Token]) -> bool:
    """Conservatively exclude a possible proof when data evidence is absent."""
    if keyword == "let" or rhs[0].value not in {"by", "sorry", "admit"}:
        return False
    part = rhs[: term_end(rhs, 0)]
    if _annotated_data(part):
        return False
    # A pipeline on a leading placeholder can produce data. Inside
    # a tactic, rewriting or piping is part of the tactic itself.
    return part[0].value == "by" or not any(
        part[k].value in {"|>", "▸"} for k in outer_indices(part)
    )
