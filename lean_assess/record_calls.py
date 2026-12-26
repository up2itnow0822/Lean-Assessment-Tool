"""Read the remaining parameter layouts of a grouped or partly applied function."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import (
    application,
    application_groups,
    atomic_arguments,
    lambda_call,
    operands,
    outer_pipes,
    spine,
)
from .case_values import subject
from .model import Token
from .names import Declaration, Exports, Shape
from .prop_types import PropNames
from .type_arguments import matched_operands, partition_arguments
from .type_terms import group_indices, matching_pairs, ungroup
from .value_scope import complete_application

CallParts = tuple[list[Token], list[list[Token]]]
Input = tuple[list[Token], Shape]


def callee_position(scope: PropNames, term: list[Token]) -> int:
    """A forward pipe applies the getter after the pipe, even when grouped."""
    if not any(t.value == "|>" for t in term) or scope.operator_override("|>"):
        return 0
    parts = spine(term)
    if parts and parts[0][0].kind == "ident":
        return term.index(parts[0][0])
    return 0


def supplied_to(key: str, term: list[Token]) -> list[list[Token]]:
    call = application(term)
    return call.args if call and call.name == key and not call.explicit else []


def _piped(scope: PropNames, term: list[Token], pos: int) -> CallParts | None:
    """A forward pipe supplies one value to the entire right-hand side."""
    if not pos or pos + 1 == len(term) or scope.operator_override(term[pos].value):
        return None
    before, after = term[:pos], term[pos + 1 :]
    if term[pos].value != "|>":
        return before, [after]
    return (after, [before]) if after[0].value != "." else None


def _ordinary(term: list[Token], outer: list[int]) -> CallParts | None:
    parts = application_groups(term, outer)
    if len(parts) > 2 and parts[1][0].value == ".":
        parts = operands(term)
    if len(parts) < 2 or not atomic_arguments(parts[1:]):
        return None
    return parts[0], parts[1:]


def staged_call(scope: PropNames, term: list[Token]) -> CallParts | None:
    """Separate a selected callable from the arguments to that callable."""
    term = ungroup(term)
    if len(term) < 2 or term[0].value in {"let", "fun", "λ", "by", "if", "match", "do"}:
        return None
    pairs = matching_pairs(term)
    right, left = outer_pipes(term, pairs)
    if right >= 0 or left < len(term):
        return _piped(scope, term, left if left < len(term) else right)
    if term[0].value == "(" and (call := lambda_call(term, scope.notation.argument)):
        if not (extra := call[2]):
            return None
        return term[: term.index(extra[0][0])], extra
    return _ordinary(term, group_indices(term, pairs, 0, len(term)))


def _inputs(fn: Declaration, args: list[list[Token]]) -> Iterator[Input]:
    """A named argument can precede a missing index on a stored getter."""
    if fn.witness or fn.predicate or not fn.inputs:
        return
    pairs = list(matched_operands(fn.inputs, args, False))
    if len(pairs) != len(args):
        return
    named, _ = partition_arguments(args)
    complete = complete_application(fn.inputs, args, False)
    for param, arg in pairs:
        if not complete and param.name not in named:
            continue
        if param.shape and param.proof is False and not param.implicit:
            yield arg, param.shape


def staged_inputs(scope: PropNames, env: Exports, stage: CallParts) -> Iterator[Input]:
    """Determine each input in the function's own scope, before a result coercion."""
    head, args = stage
    if head[0].kind != "ident" and head[0].value != "(":
        return
    fn = subject(scope, env, head)
    values = list(_inputs(fn, args))
    if values or len(args) < 2:
        yield from values
        return
    # A generic getter may acquire a concrete final slot only once it
    # sees its receiver. Do not re-order named arguments when staging.
    if not partition_arguments(args)[0]:
        prefix = head + [t for part in args[:-1] for t in part]
        yield from _inputs(subject(scope, env, prefix), args[-1:])
