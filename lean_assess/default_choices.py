"""Propagate the expected type into each operand of a conditional or collection."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import split_at
from .case_terms import arms, let_pattern, separate
from .model import Token
from .number_types import NumberTypes
from .type_arguments import Context
from .type_terms import conditional_arms, group_indices, matching_pairs, ungroup


def shared(args: list[list[Token]], numbers: NumberTypes) -> Iterator[tuple[list[Token], Context]]:
    context = Context.INFER
    for arg in args:
        yield arg, context
        if not numbers.flexible(arg):
            context = Context.FIXED


def _local_operand(head: list[Token]) -> bool:
    """Peel repeated checks of the same local, including ((k : Nat) : Nat)."""
    simple = ungroup(head)
    while len(simple) > 2:
        stop = matching_pairs(simple).get(0, 0) + 1
        if stop >= len(simple) or simple[stop].value != ":":
            break
        simple = ungroup(simple[:stop])
    return len(simple) == 1 and simple[0].kind == "ident"


def ascribed(
    term: list[Token], colon: int, context: Context
) -> Iterator[tuple[list[Token], Context]]:
    """Checking a local against Nat does not replace its actual type.

    A written type does constrain a polymorphic application such as id k.
    A placeholder leaves the type open to inference.
    """
    head, typ = term[:colon], term[colon + 1 :]
    yield typ, Context.OPEN
    bare = _local_operand(head)
    yield head, context if bare or [t.value for t in ungroup(typ)] == ["_"] else Context.FIXED


def if_terms(
    term: list[Token], outer: list[int], context: Context, numbers: NumberTypes
) -> Iterator[tuple[list[Token], Context]]:
    if not (arms := conditional_arms(term, outer)):
        return
    first, last = arms
    start = 3 if first > 3 and term[2].value == ":" else 1
    if let_pattern(term[1:first]):
        parts = separate(term[2:first], ":=")
        if len(parts) == 2:
            yield parts[1], Context.INFER
    else:
        yield term[start:first], Context.OPEN
    outcomes = [term[first + 1 : last], term[last + 1 :]]
    yield from _choices(outcomes, context, numbers)


def match_terms(
    term: list[Token], context: Context, numbers: NumberTypes
) -> Iterator[tuple[list[Token], Context]]:
    cases = list(arms(term))
    if cases:
        # The matcher receives each subject with its inferred type,
        # even when the branch result has a concrete expected type.
        for item in cases[0].subjects:
            yield item, Context.INFER
        yield from _choices([row.result for row in cases], context, numbers)


def _choices(
    outcomes: list[list[Token]], context: Context, numbers: NumberTypes
) -> Iterator[tuple[list[Token], Context]]:
    if context == Context.FIXED:
        for item in outcomes:
            yield item, context
    else:
        yield from shared(outcomes, numbers)


def items(
    term: list[Token], context: Context, common: bool, numbers: NumberTypes
) -> Iterator[tuple[list[Token], Context]]:
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    items = list(split_at(term, [i for i in outer if term[i].value == ","]))
    if common and context != Context.FIXED:
        yield from shared(items, numbers)
    else:
        for item in items:
            yield item, Context.FIXED if context == Context.FIXED else Context.INFER
