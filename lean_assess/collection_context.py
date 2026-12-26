"""Propagate a known record layout through builtin expression forms."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import applied_lambda, placeholder
from .constructor_types import input_shape
from .identifiers import canonical, components, first_component
from .mapped_wrappers import available
from .model import Token
from .names import Exports, FieldType, Shape
from .operand_types import Pattern, Signature, layouts
from .prop_types import PropNames
from .record_bindings import binding_source, named
from .sequence_literals import index_at, opener
from .type_terms import Binding, group_indices, local_binding, matching_pairs
from .value_scope import literal_receiver

Target = tuple[list[Token], FieldType]


def _index(scope: PropNames, term: list[Token], pos: int, shape: Shape) -> FieldType:
    """Only a complete index applies the result layout to the literal's elements."""
    if scope.competing("instance GetElem") or scope.operator_override("["):
        return ""
    pairs = matching_pairs(term)
    if not index_at(term, pairs, pos):
        return ""
    end = pairs[pos] + 1
    if end == len(term):
        return shape
    if end + 1 != len(term) or term[end - 1].end != term[end].start:
        return ""
    return _marker(scope, term[end].value, shape)


def _marker(scope: PropNames, marker: str, shape: Shape) -> FieldType:
    if marker == "!":
        return shape
    if marker != "?" or scope.competing("instance GetElem?"):
        return ""
    return shape.sequence[1] if shape.sequence and shape.sequence[0] == "Option" else ""


def _unary_element(sig: Signature, owner: str) -> int | None:
    """Read the element variable of an operation that takes just its receiver."""
    inputs = [slot.typ for slot in sig.slots if not slot.implicit and not slot.default]
    if len(inputs) != 1 or not isinstance(receiver := inputs[0], Pattern):
        return None
    if receiver.owner != owner or len(receiver.args) != 1:
        return None
    return receiver.args[0] if isinstance(receiver.args[0], int) else None


def _converted(scope: PropNames, env: Exports, owner: str, path: str) -> str | None:
    """A unary projection can preserve the element type or select the element itself."""
    for label in components(path):
        key = owner + "." + label
        sig = layouts().get(key)
        if not owner or not sig or not available(scope, env, "_root_." + key):
            return None
        if (element := _unary_element(sig, owner)) is None:
            return None
        if sig.result == element:
            owner = ""
        elif isinstance(sig.result, Pattern) and sig.result.args == (element,):
            owner = sig.result.owner
        else:
            return None
    return owner


def _selected(
    scope: PropNames, term: list[Token], pos: int, owner: str | None, shape: Shape
) -> FieldType:
    """An empty owner means a getter has already selected the element."""
    if owner is None:
        return ""
    if pos < len(term):
        return _index(scope, term, pos, shape) if owner in {"List", "Array", "Vector"} else ""
    if not owner:
        return shape
    return shape.sequence[1] if shape.sequence and shape.sequence[0] == owner else ""


def _literal(scope: PropNames, env: Exports, term: list[Token], shape: Shape) -> Target | None:
    start = opener(term)
    if term[start].value != "[":
        return None
    pos = matching_pairs(term).get(start, len(term)) + 1
    if pos >= len(term) or not (value := literal_receiver(scope, term[:pos])):
        return None
    name = value.receiver_type.removeprefix("_root_.")
    if pos + 1 < len(term) and term[pos].value == "." and term[pos + 1].kind == "ident":
        dest = _converted(scope, env, name, canonical(term[pos + 1].value))
        item = _selected(scope, term, pos + 2, dest, shape)
    else:
        item = _index(scope, term, pos, shape)
    return (term[:pos], Shape((), constructor=None, sequence=(name, item))) if item else None


def _bound(scope: PropNames, env: Exports, binding: Binding, shape: Shape) -> Iterator[Target]:
    """Only a direct use of this binder can constrain its untyped initializer."""
    key, head, typ, rhs, body = binding
    if key in {"", "_"} or head or typ:
        return
    result, written = binding_source(scope, env, key, body)
    layout = written or shape
    if named(result, key):
        yield rhs, layout
        return
    if not result or result[0].kind != "ident" or not (value := literal_receiver(scope, rhs)):
        return
    name = canonical(result[0].value)
    if first_component(name) != key:
        return
    owner = value.receiver_type.removeprefix("_root_.")
    path = name[len(key) + 1 :]
    dest = _converted(scope, env, owner, path) if path else owner
    if item := _selected(scope, result, 1, dest, layout):
        yield rhs, Shape((), constructor=None, sequence=(owner, item))


def _parameter(
    scope: PropNames,
    env: Exports,
    param: tuple[str, list[Token], list[Token]],
    body: list[Token],
    shape: Shape,
) -> Iterator[Target]:
    key, typ, arg = param
    if typ and not placeholder(typ):
        if domain := input_shape(scope, typ, env):
            yield arg, domain
        return
    value, written = binding_source(scope, env, key, body)
    if named(value, key):
        yield arg, written or shape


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
        yield from _bound(scope, env, binding, shape)
        return
    if term[0].value == "(" and (parts := applied_lambda(term, scope.notation.argument)):
        params, body = parts
        if len(params) == 1:
            yield from _parameter(scope, env, params[0], body, shape)
        yield body, shape
        return
    if literal := _literal(scope, env, term, shape):
        yield literal
        return
    yield from _operands(scope, term, shape)
