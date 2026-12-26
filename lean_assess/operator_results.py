"""Identify the receiver of a method on a standard binary expression."""

from __future__ import annotations

from collections.abc import Callable

from .application_terms import direct_hole, split_at
from .choice_values import empty_owner, shared_collection
from .local_terms import standard_arithmetic
from .model import Token
from .names import Declaration, Exports
from .open_scope import APPEND_ARITIES, ARITHMETIC_CLASSES
from .type_terms import group_indices, matching_pairs, ungroup
from .value_scope import ValueScope, literal_receiver, whole_application

Reader = Callable[[list[Token]], Declaration]


def _sequence(scope: ValueScope, value: list[Token], read: Reader) -> Declaration | None:
    term = ungroup(value)
    if len(term) == 1 and term[0].value.startswith(('literal:"', "literal:r")):
        return Declaration(False, receiver_type="_root_.String")
    item = read(value)
    if literal := literal_receiver(scope, term):
        return Declaration(False, receiver_type=literal.receiver_type, components=item.components)
    name = item.receiver_type.removeprefix("_root_.")
    if not item.receiver_type.startswith("_root_.") or name not in APPEND_ARITIES or item.witness:
        return None
    if item.arity is None:
        return item
    if len(term) == 1:
        return item if item.arity.accepts(0) else None
    return item if whole_application(term, item) else None


def _append_at(term: list[Token]) -> int | None:
    outside = group_indices(term, matching_pairs(term), 0, len(term))
    indices = [i for i in outside if term[i].value == "++"]
    if not indices or not indices[0] or indices[-1] + 1 == len(term):
        return None
    return indices[0]


def _appended(
    scope: ValueScope, env: Exports, term: list[Token], read: Reader
) -> Declaration | None:
    if scope.operator_override("++") or scope.competing("instance HAppend"):
        return None
    if (pos := _append_at(term)) is None:
        return None
    # A heterogeneous or unknown append need not return either operand.
    left = _sequence(scope, term[:pos], read)
    right = _sequence(scope, term[pos + 1 :], read)
    if not left or not right or left.receiver_type != right.receiver_type:
        return None
    if shared := shared_collection((left, right)):
        return shared
    owner = left.receiver_type.removeprefix("_root_.")
    fields = ()
    if empty_owner(scope, env, term[:pos]) == owner:
        fields = right.components
    elif empty_owner(scope, env, term[pos + 1 :]) == owner:
        fields = left.components
    return Declaration(False, receiver_type=left.receiver_type, data_result=True, components=fields)


def operator_result(
    scope: ValueScope, env: Exports, term: list[Token], read: Reader
) -> Declaration | None:
    """An operator on known data can supply the type for a later dot."""
    if not 3 <= len(term) <= 96:
        return None
    if any(t.value == "++" for t in term) and (value := _appended(scope, env, term, read)):
        return value
    if any(t.value in ARITHMETIC_CLASSES for t in term):
        return _numeric_result(scope, term, read)
    return None


def numeral(scope: ValueScope, term: list[Token]) -> bool:
    """A decimal natural can take the default type when context leaves it free."""
    value = ungroup(term)
    return (
        len(value) == 1
        and value[0].kind == "number"
        and value[0].value.replace("_", "").isdecimal()
        and not scope.competing("instance OfNat")
    )


def _operators(scope: ValueScope, term: list[Token]) -> list[int]:
    outside = group_indices(term, matching_pairs(term), 0, len(term))
    cuts = [i for i in outside if term[i].value in ARITHMETIC_CLASSES]
    for i in cuts:
        if not standard_arithmetic(term, i, scope):
            return []
        if scope.competing("instance " + ARITHMETIC_CLASSES[term[i].value]):
            return []
    return cuts


def _numeric_result(scope: ValueScope, term: list[Token], read: Reader) -> Declaration | None:
    """Require a known Nat operand and check every operand at the same depth.

    Numerals are overloaded. A Nat exponent alone says nothing about
    the base. Neither inference applies through user-defined operators.
    """
    if not (cuts := _operators(scope, term)):
        return None
    known = False
    for index, part in enumerate(split_at(term, cuts)):
        # A missing operand supplies no type of its own. Require the
        # other operand to establish Nat under the standard operations.
        if numeral(scope, part) or direct_hole(part):
            continue
        value = read(part)
        if value.receiver_type != "_root_.Nat" or value.inputs or value.witness:
            return None
        if index == 0 or term[cuts[index - 1]].value != "^":
            known = True
    return Declaration(False, receiver_type="_root_.Nat", data_result=True) if known else None
