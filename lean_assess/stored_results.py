"""Retain an inferred method owner through a local or a file-level binding."""

from __future__ import annotations

from dataclasses import replace

from .application_terms import data_result
from .case_fields import _FIELDS
from .case_values import subject
from .identifiers import canonical, first_component
from .input_roles import explicit_inputs
from .model import Token
from .names import Arity, Declaration, Exports, Parameters
from .specialization import arity, callback_parts
from .type_ascriptions import ascribed_domain
from .type_terms import matching_pairs, ungroup
from .typed_aliases import alias_signature
from .value_scope import ValueScope

_GETTERS = set().union(*_FIELDS.values())


def _selection(rhs: list[Token]) -> bool:
    if not 1 <= len(rhs) <= 96:
        return False
    base = ungroup(rhs)
    if base and base[0].value in {"if", "match", "id", "_root_.id", "show", "let", "by", "@"}:
        return True
    if len(base) >= 3 and (
        base[1].value == ":" or base[1].value in {"fun", "λ"} or ascribed_domain(rhs)
    ):
        return True
    return _projection(rhs)


def _projection(rhs: list[Token]) -> bool:
    # A single identifier may cover the entire chain, including a later method.
    return any(
        t.value == "["
        or t.kind == "ident"
        and not _GETTERS.isdisjoint(t.value.split("."))
        or t.value in {"1", "2"}
        and i
        and rhs[i - 1].value == "."
        for i, t in enumerate(rhs)
    )


def _local_method(env: Exports, rhs: list[Token]) -> bool:
    """A helper can return the result of a method on one of its parameters."""
    if not env or not 1 <= len(rhs) <= 96:
        return False
    term = ungroup(rhs)
    if len(term) >= 5 and term[0].value == "(":
        end = matching_pairs(term).get(0, len(term)) + 1
        return end < len(term) and term[end].value == "."
    if not term or term[0].kind != "ident":
        return False
    key = canonical(term[0].value)
    first = first_component(key)
    return first != key and first in env


def _getter(scope: ValueScope, entry: Declaration, decl: Declaration) -> Declaration:
    """Keep a getter's own remaining slots ahead of the callable it will produce."""
    if not entry.receiver_type or not entry.arity or not entry.data_result:
        return decl
    if decl.arity and decl.arity != entry.arity:
        return decl
    if not _pending_result(scope, entry):
        return decl
    return replace(
        decl,
        receiver_type=entry.receiver_type,
        arity=entry.arity,
        inputs=entry.inputs,
        data_result=True,
        value_shape=entry.value_shape or decl.value_shape,
        components=entry.components or decl.components,
    )


def _pending_result(scope: ValueScope, entry: Declaration) -> bool:
    if not entry.arity or not entry.arity.total or not entry.data_result or not entry.receiver_type:
        return False
    if entry.witness or entry.predicate or entry.data_family:
        return False
    owner = scope._head(entry.receiver_type, None)
    if not owner.function_domain and not owner.data_family:
        return False
    return (
        len(entry.inputs) >= entry.arity.total
        and entry.inputs[entry.arity.total :] == owner.function_domain
    )


def inferred_result(
    scope: ValueScope, env: Exports, rhs: list[Token], decl: Declaration, head: list[Token]
) -> Declaration:
    """Keep the result in the scope of the parameters, before adding their input slots."""
    if data_result(rhs):
        decl = replace(decl, data_result=True)
    if not head or head[-1].value != ":=":
        return decl
    if len(head) == 1:
        decl = alias_signature(scope, rhs, decl)
    return saved_element(scope, env, rhs, decl)


def with_parameters(scope: ValueScope, decl: Declaration, slots: Parameters) -> Declaration:
    """Keep a returned getter's remaining arguments after a helper's own parameters."""
    if decl.arity and decl.inputs and decl.data_result and decl.receiver_type:
        extra = decl.arity.total - sum(not slot.implicit for slot in slots)
        if 0 < extra <= len(decl.inputs) and (
            scope._head(decl.receiver_type, None).function_domain or extra == len(decl.inputs)
        ):
            slots += decl.inputs[:extra]
    return replace(decl, inputs=slots)


def _lambda(
    scope: ValueScope, env: Exports, term: list[Token], decl: Declaration
) -> Declaration | None:
    """A typed lambda can return a function with a different method namespace."""
    if not 1 <= len(term) <= 96 or term[0].value not in {"fun", "λ", "("}:
        return None
    if not (parts := callback_parts(ungroup(term))):
        return None
    head, body = parts
    if not (context := explicit_inputs(scope, head, env)):
        return None
    slots, local = context
    result = subject(scope, local, body)
    if not slots:
        return None
    bound = arity(head, [])
    if result.arity and _pending_result(scope, result):
        bound = bound.followed_by(result.arity)
        slots += result.inputs[: result.arity.total]
    elif not _resolved(scope, result):
        return None
    return replace(
        decl,
        receiver_type=result.receiver_type,
        arity=bound,
        inputs=slots,
        data_result=True,
        components=result.components,
        value_shape=result.value_shape,
    )


def saved_element(
    scope: ValueScope, env: Exports, rhs: list[Token], decl: Declaration
) -> Declaration:
    """A file-level selection needs the same method namespace as a local let."""
    if decl.witness or decl.predicate or decl.data_family:
        return decl
    if result := _lambda(scope, env, rhs, decl):
        return result
    if not _selection(rhs) and not _local_method(env, rhs):
        return _result_layout(scope, env, rhs, decl)
    entry = subject(scope, env, rhs)
    if entry.arity and entry.arity.total:
        return _getter(scope, entry, decl)
    if not _resolved(scope, entry):
        return decl
    return replace(
        decl,
        receiver_type=entry.receiver_type,
        arity=Arity(0, 0),
        inputs=entry.inputs,
        data_result=True,
        components=entry.components or decl.components,
        value_shape=entry.value_shape or decl.value_shape,
    )


def _resolved(scope: ValueScope, entry: Declaration) -> bool:
    """Only retain an actual value with no parameters left ahead of its result."""
    if not entry.receiver_type:
        return False
    if entry.witness or entry.predicate or entry.data_family:
        return False
    nominal = scope._head(entry.receiver_type, None)
    if entry.inputs:
        return nominal.function_domain == entry.inputs
    return entry.data_result or nominal.data_family


def _result_layout(
    scope: ValueScope, env: Exports, tokens: list[Token], decl: Declaration
) -> Declaration:
    """A call like `let xs := load 0` can carry a record layout from its result type."""
    if (
        not 1 < len(tokens) <= 96
        or decl.value_shape
        or decl.receiver_type.removeprefix("_root_.") not in {"List", "Array", "Vector", "Option"}
    ):
        return decl
    entry = subject(scope, env, tokens)
    if entry.value_shape and entry.receiver_type == decl.receiver_type and not entry.inputs:
        return replace(decl, value_shape=entry.value_shape)
    return decl
