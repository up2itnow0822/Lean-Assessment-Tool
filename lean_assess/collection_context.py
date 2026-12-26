"""Propagate a known record layout through builtin expression forms."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import applied_lambda
from .identifiers import canonical, components
from .mapped_wrappers import available
from .model import Token
from .names import Exports, FieldType, Shape
from .operand_types import Pattern, layouts
from .prop_types import PropNames
from .sequence_literals import opener
from .type_terms import group_indices, local_binding, matching_pairs, ungroup
from .value_scope import literal_receiver

Target = tuple[list[Token], FieldType]


def _index(scope: PropNames, term: list[Token], pos: int, shape: Shape) -> FieldType:
    """Only a complete index applies the result layout to the literal's elements."""
    if scope.competing("instance GetElem") or scope.operator_override("["):
        return ""
    if term[pos].value != "[" or term[pos - 1].end != term[pos].start:
        return ""
    end = matching_pairs(term).get(pos, -1) + 1
    if end == len(term):
        return shape
    if not end or end + 1 != len(term) or term[end - 1].end != term[end].start:
        return ""
    return _marker(scope, term[end].value, shape)


def _marker(scope: PropNames, marker: str, shape: Shape) -> FieldType:
    if marker == "!":
        return shape
    if marker != "?" or scope.competing("instance GetElem?"):
        return ""
    return shape.sequence[1] if shape.sequence and shape.sequence[0] == "Option" else ""


def _converted(scope: PropNames, env: Exports, owner: str, member: Token) -> str:
    """Walk only unary projections with exactly the same element variable."""
    if member.kind != "ident":
        return ""
    for label in components(canonical(member.value)):
        key = owner + "." + label
        sig = layouts().get(key)
        if (
            not sig
            or not isinstance(sig.result, Pattern)
            or not available(scope, env, "_root_." + key)
        ):
            return ""
        supplied = [slot.typ for slot in sig.slots if not slot.implicit]
        if len(sig.result.args) != 1 or not isinstance(sig.result.args[0], int):
            return ""
        if supplied != [Pattern(owner, sig.result.args)]:
            return ""
        owner = sig.result.owner
    return owner


def _literal(scope: PropNames, env: Exports, term: list[Token], shape: Shape) -> Target | None:
    start = opener(term)
    if term[start].value != "[":
        return None
    pos = matching_pairs(term).get(start, len(term)) + 1
    if pos >= len(term) or not (value := literal_receiver(scope, term[:pos])):
        return None
    name = value.receiver_type.removeprefix("_root_.")
    item = _index(scope, term, pos, shape)
    if pos + 2 == len(term) and term[pos].value == "." and shape.sequence:
        dest = _converted(scope, env, name, term[pos + 1])
        if dest == shape.sequence[0]:
            item = shape.sequence[1]
    return (term[:pos], Shape((), constructor=None, sequence=(name, item))) if item else None


_OPERATORS = {
    "<$>": (("Functor", "Applicative", "Monad"), ("<", "$", ">")),
    "<|>": (("OrElse", "Alternative"), ("<|", ">")),
    ">>=": (("Bind", "Monad"), (">", ">=")),
}


def _operation(scope: PropNames, term: list[Token], i: int) -> str:
    for spelling, (classes, parts) in _OPERATORS.items():
        tokens = term[i : i + len(parts)]
        if tuple(t.value for t in tokens) != parts:
            continue
        if any(a.end != b.start for a, b in zip(tokens, tokens[1:], strict=False)):
            continue
        if scope.operator_override(spelling) or any(
            scope.competing("instance " + c) for c in classes
        ):
            return ""
        return spelling
    return ""


def _split(scope: PropNames, term: list[Token]) -> tuple[int, int, str] | None:
    """Only an outer operator can determine the whole callback's result."""
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    for i in outer:
        if term[i].value in {"fun", "λ", "by", "match", "if", "<;>", "|>", "let", ":="}:
            return None
        if i and (operator := _operation(scope, term, i)):
            end = i + len(_OPERATORS[operator][1])
            return (i, end, operator) if end < len(term) else None
    return None


def _operands(scope: PropNames, term: list[Token], shape: Shape) -> Iterator[Target]:
    """For map and bind only the callback returns the new element or collection."""
    if not shape.sequence:
        return
    owner, field = shape.sequence
    if owner not in {"List", "Array", "Option"}:
        return
    if pair := _split(scope, term):
        i, end, operator = pair
        if operator == "<|>" and owner == "Option":
            yield term[:i], shape
            yield term[end:], shape
        elif operator == "<$>" and field:
            yield term[:i], Shape((), constructor=None, callback=field)
        elif operator == ">>=" and owner == "Option":
            yield term[end:], Shape((), constructor=None, callback=shape)


def surrounding(
    scope: PropNames, env: Exports, term: list[Token], shape: Shape
) -> Iterator[Target]:
    """Every target is a proper, contiguous part of the expression."""
    if not term:
        return
    if term[0].value == "let" and (binding := local_binding(term)):
        key, head, typ, rhs, body = binding
        result = ungroup(body)
        if key and not head and not typ and len(result) == 1 and canonical(result[0].value) == key:
            yield rhs, shape
        return
    if term[0].value == "(" and (parts := applied_lambda(term, scope.notation.argument)):
        yield parts[1], shape
        return
    if literal := _literal(scope, env, term, shape):
        yield literal
        return
    yield from _operands(scope, term, shape)
