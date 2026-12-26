"""Propagate a known record layout through builtin expression forms."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import placeholder
from .case_values import subject
from .collection_operands import LayoutReader, local_inputs
from .constructor_types import input_shape
from .identifiers import canonical
from .lambda_applications import invoke
from .mapped_wrappers import unwrapped
from .model import Token
from .names import Declaration, Exports, FieldType, Shape
from .prop_types import PropNames
from .record_bindings import (
    binding_source,
    function,
    invocation_inputs,
    named,
    record_lambda,
    stored_value,
)
from .record_calls import supplied_to
from .record_sequences import SequenceSelection
from .sequence_literals import index_at, opener
from .type_terms import Binding, group_indices, local_binding, matching_pairs, ungroup
from .value_scope import literal_receiver

Target = tuple[list[Token], FieldType]


def _receiver(
    scope: PropNames, env: Exports, term: list[Token], pairs: dict[int, int]
) -> tuple[int, str] | None:
    start = opener(term)
    pos = pairs.get(start, len(term)) + 1
    if pos >= len(term):
        return None
    if term[start].value == "[":
        value = literal_receiver(scope, term[:pos])
    elif term[start].value == "(" and index_at(term, pairs, pos):
        value = subject(scope, env, term[:pos])
    else:
        return None
    if not value:
        return None
    return pos, value.receiver_type.removeprefix("_root_.")


def _literal(scope: PropNames, env: Exports, term: list[Token], shape: Shape) -> list[Target]:
    pairs = matching_pairs(term)
    if not (result := _receiver(scope, env, term, pairs)):
        return []
    pos, name = result
    path = ""
    end = pos
    if pos + 1 < len(term) and term[pos].value == "." and term[pos + 1].kind == "ident":
        path = canonical(term[pos + 1].value)
        end += 2
        if end < len(term) and not index_at(term, pairs, end):
            return []
    selected = SequenceSelection(scope, env, term)
    if not (item := selected.element(name, end, path, shape)):
        return []
    layout = Shape((), constructor=None, sequence=(name, item))
    return [(term[:pos], layout), *((v, item) for v in selected.defaults)]


def _container(scope: PropNames, env: Exports, rhs: list[Token]) -> Declaration | None:
    if stored := stored_value(scope, env, rhs, local_inputs):
        return stored
    if literal_receiver(scope, rhs) or unwrapped(scope, env, ungroup(rhs), "Option"):
        value = subject(scope, env, rhs)
        if value.receiver_type.removeprefix("_root_.") in {"List", "Array", "Vector", "Option"}:
            return value
    return None


def _record_input(value: Declaration, depth: int = 0) -> bool:
    """A selected function can itself be stored inside a pair or another collection."""
    if any(p.shape and p.proof is False and not p.implicit for p in value.inputs):
        return True
    return depth < 12 and any(_record_input(item, depth + 1) for item in value.components)


def _contains_record(body: list[Token]) -> bool:
    return any(t.value in {"⟨", "{"} for t in body)


def _bound(
    scope: PropNames, env: Exports, binding: Binding, shape: Shape | None
) -> Iterator[Target]:
    """Only a direct use of this binder can constrain its untyped initializer."""
    key, head, typ, rhs, body = binding
    if key in {"", "_"} or typ:
        return
    if (fn := record_lambda(scope, env, rhs, local_inputs, head)) and fn.pending:
        yield from invocation_inputs(scope, env | {canonical(key): fn.pending}, body, local_inputs)
        return
    if not head:
        yield from _initializer(scope, env, binding, shape)


def _initializer(
    scope: PropNames, env: Exports, binding: Binding, shape: Shape | None
) -> Iterator[Target]:
    key, _, _, rhs, body = binding
    value = _container(scope, env, rhs)
    if value and _contains_record(body) and _record_input(value):
        yield from invocation_inputs(scope, env | {key: value}, body, local_inputs)
    receiver = (value, shape) if value else None
    result, written = binding_source(scope, env, key, body, local_inputs, receiver)
    if not value and (args := supplied_to(key, result)):
        yield from LayoutReader(scope, env).resumed(rhs, args, written or shape)
        return
    if not (layout := written or shape):
        return
    if named(result, key):
        yield rhs, layout
    elif source := SequenceSelection(scope, env, result).bound(value, key, layout):
        yield rhs, source


def _parameter(
    scope: PropNames,
    env: Exports,
    param: tuple[str, list[Token], list[Token]],
    body: list[Token],
    shape: Shape | None,
) -> Iterator[Target]:
    key, typ, arg = param
    if key and _contains_record(body):
        fn = function(scope, env, arg, typ, local_inputs)
        if fn.inputs:
            yield from invocation_inputs(scope, env | {canonical(key): fn}, body, local_inputs)
    if typ and not placeholder(typ):
        if domain := input_shape(scope, typ, env):
            yield arg, domain
        return
    value, written = binding_source(scope, env, key, body, local_inputs)
    if named(value, key) and (layout := written or shape):
        yield arg, layout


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
    scope: PropNames, env: Exports, term: list[Token], shape: Shape | None
) -> Iterator[Target]:
    """Every target is a proper, contiguous part of the expression."""
    if not term:
        return
    if term[0].value in {"let", "have"} and (binding := local_binding(term)):
        yield from _bound(scope, env, binding, shape)
        return
    if fn := record_lambda(scope, env, term, local_inputs):
        yield from fn.supplied(shape)
        return
    if (parts := invoke(scope, term)) and not parts[2]:
        params, body, _ = parts
        if len(params) == 1:
            yield from _parameter(scope, env, params[0], body, shape)
        if shape:
            yield body, shape
        return
    if shape:
        yield from _literal(scope, env, term, shape) or _operands(scope, term, shape)
