"""Bound local terms and classify untyped hypothesis initializers."""

from __future__ import annotations

from .application_terms import split_at
from .declaration_header import LOCAL_BINDINGS, typed_assignment
from .identifiers import canonical
from .lexer import CLOSE, OPEN
from .mapped_wrappers import piped_method
from .model import Token
from .names import Exports
from .open_scope import ARITHMETIC
from .resolution import DATA
from .scoped import operand_start
from .syntax import outer_indices
from .type_terms import group_indices, matching_pairs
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
    # A proof can be the receiver of a call returning data, as in
    # (Eq.refl Nat).mp amount. Only selectors after the proof matter.
    if any(t.value == "(" for t in tokens[:start]):
        pairs = matching_pairs(tokens)
        for i in range(start):
            end = pairs.get(i, len(tokens))
            if end + 1 < len(tokens) and tokens[end + 1].value == ".":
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
    # A braced tactic can finish an untyped local before the next call.
    # An unbraced tactic may still be using a semicolon for sequencing.
    if local or (base.value == "by" and i + 1 < len(tokens) and tokens[i + 1].value == "{"):
        ends.add(";")
    indent = _indent(tokens, i, local, binding)
    for j in range(i + 1, len(tokens)):
        t = tokens[j]
        if not depth and (t.value in ends or (t.line > base.line and t.column <= indent)):
            return j
        depth += int(t.value in OPEN) - int(t.value in CLOSE)
    return len(tokens)


def hint_end(tokens: list[Token], i: int) -> int:
    for j in range(i + 1, len(tokens)):
        if tokens[j].line > tokens[i].line and tokens[j].column <= tokens[i].column:
            return j
        if tokens[j].value in CLOSE and tokens[j].line == tokens[i].line:
            return term_end(tokens, i)
    return len(tokens)


def binding_separator(tokens: list[Token], i: int) -> int | None:
    # Bound header work even for adversarial, unfinished "let" chains.
    head = tokens[i + 1 : i + 97]
    # Local recursion can give equations directly after a return type.
    stops = {":=", "|"} if head and head[0].value == "rec" else {":="}
    for j in outer_indices(head):
        word = head[j].value
        if word in stops:
            return i + j + 1
        if word in LOCAL_BINDINGS:
            k = typed_assignment(head, j)
            return None if k is None else i + k + 1
        # A later assignment cannot supply the value of a monadic bind.
        if word in {";", "←", "<-"}:
            break
    return None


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


# Both inputs of the standard HAdd, HSub, HMul, HDiv, HMod and HPow
# classes have sort Type. User notation can take a proof instead.
def standard_arithmetic(tokens: list[Token], op: int, scope: ValueScope) -> bool:
    if op <= 0 or op + 1 >= len(tokens):
        return False
    t = tokens[op]
    if t.value not in ARITHMETIC or scope.operator_override(t.value):
        return False
    # A tightly joined marker can belong to a longer user token or a
    # term macro. In particular, html% is not necessarily a remainder.
    return tokens[op - 1].end < t.start and t.end < tokens[op + 1].start


def _arithmetic(tokens: list[Token], start: int, end: int, scope: ValueScope) -> bool:
    if standard_arithmetic(tokens, start - 1, scope):
        return True
    # In `fee (by ...) + 1` the parenthesized tactic is an argument
    # of fee. Only use the following operator at an expression boundary.
    if not operand_start(tokens, start):
        return False
    return standard_arithmetic(tokens, end + 1, scope)


def grouped_value(tokens: list[Token], pairs: dict[int, int], i: int, scope: ValueScope) -> bool:
    """A data ascription or a complete parenthesized arithmetic operand."""
    start = i - 1
    while start >= 0 and tokens[start].value == "(" and start in pairs:
        end = pairs[start]
        if end > i + 2 and tokens[end - 2].value == ":" and tokens[end - 1].value in DATA:
            return True
        if _arithmetic(tokens, start, end, scope):
            return True
        # A pipeline, field selection or another operation after
        # the inner group may turn proof input into a data result.
        outer = pairs.get(start - 1)
        if outer != end + 1 and not (outer == end + 3 and tokens[end + 1].value == ":"):
            break
        start -= 1
    return False


def arithmetic_operands(scope: ValueScope, term: list[Token]) -> list[list[Token]]:
    """In n + price t, the domain of price still constrains t independently."""
    if not 3 <= len(term) <= 96:
        return []
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    if any(term[i].value in {"fun", "λ", "let", "have", "by", "if", "match", "do"} for i in outer):
        return []
    cuts = [i for i in outer if standard_arithmetic(term, i, scope)]
    return list(split_at(term, cuts)) if cuts else []


def grouped_receiver(scope: ValueScope, term: list[Token]) -> list[Token]:
    """A field can consume a grouped call whose arguments have their own types."""
    if not any(t.value == "." for t in term):
        return []
    pairs = matching_pairs(term)
    if pipe := piped_method(scope, term, pairs):
        return term[:pipe]
    if term[0].value != "(":
        return []
    end = pairs.get(0, len(term)) + 1
    if end + 1 < len(term) and term[end].value == "." and term[end - 1].end == term[end].start:
        return term[:end]
    return []
