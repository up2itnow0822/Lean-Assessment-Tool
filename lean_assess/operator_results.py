"""Identify the receiver of a method on a standard binary expression."""

from __future__ import annotations

from collections.abc import Callable

from .application_terms import application
from .identifiers import first_component
from .local_terms import standard_arithmetic
from .model import Token
from .names import Declaration, Exports
from .open_scope import APPEND_ARITIES, ARITHMETIC_CLASSES
from .type_terms import group_indices, matching_pairs, ungroup
from .value_scope import ValueScope, literal_receiver, whole_application

Reader = Callable[[list[Token]], Declaration]


def _replicated(scope: ValueScope, env: Exports, term: list[Token]) -> str:
    """Recognize only an unshadowed call to a standard constructor."""
    if not (call := application(term)) or call.explicit or len(call.args) != 2:
        return ""
    owner, _, label = call.name.removeprefix("_root_.").rpartition(".")
    if label != "replicate" or owner not in {"List", "Array", "Vector"}:
        return ""
    if first_component(call.name) in env or scope._find(call.name, None) is not None:
        return ""
    return owner


def _sequence(scope: ValueScope, env: Exports, value: list[Token], read: Reader) -> str:
    term = ungroup(value)
    if len(term) == 1 and term[0].value.startswith(('literal:"', "literal:r")):
        return "String"
    if literal := literal_receiver(scope, term):
        return literal.receiver_type.removeprefix("_root_.")
    item = read(value)
    name = item.receiver_type.removeprefix("_root_.")
    if item.receiver_type.startswith("_root_.") and name in APPEND_ARITIES and not item.witness:
        if item.arity is None:
            return name
        if len(term) == 1:
            return name if item.arity.accepts(0) else ""
        if whole_application(term, item):
            return name
    return _replicated(scope, env, term)


def _appended(
    scope: ValueScope, env: Exports, term: list[Token], read: Reader
) -> Declaration | None:
    if scope.operator_override("++") or scope.competing("instance HAppend"):
        return None
    outside = group_indices(term, matching_pairs(term), 0, len(term))
    indices = [i for i in outside if term[i].value == "++"]
    if not indices or not indices[0] or indices[-1] + 1 == len(term):
        return None
    # A heterogeneous or unknown append need not return either operand.
    pos = indices[0]
    left = _sequence(scope, env, term[:pos], read)
    if left and left == _sequence(scope, env, term[pos + 1 :], read):
        return Declaration(False, receiver_type="_root_." + left, data_result=True)
    return None


def operator_result(
    scope: ValueScope, env: Exports, term: list[Token], read: Reader
) -> Declaration | None:
    """An operator on known data can supply the type for a later dot."""
    if not 3 <= len(term) <= 96:
        return None
    if term[-1].kind == "number" and term[-2].value in ARITHMETIC_CLASSES:
        return _numeric_result(scope, term, read)
    if any(t.value == "++" for t in term):
        return _appended(scope, env, term, read)
    return None


def _numeric_result(scope: ValueScope, term: list[Token], read: Reader) -> Declaration | None:
    """Recognize a natural number followed by a standard operation on a numeral.

    A numeral on its own is overloaded. Require an established left type
    and no competing syntax or heterogeneous arithmetic instance.
    """
    op = len(term) - 2
    if not standard_arithmetic(term, op, scope):
        return None
    if scope.competing("instance " + ARITHMETIC_CLASSES[term[op].value]):
        return None
    value = read(term[:op])
    if value.receiver_type == "_root_.Nat" and not value.inputs and not value.witness:
        return Declaration(False, receiver_type=value.receiver_type, data_result=True)
    return None
