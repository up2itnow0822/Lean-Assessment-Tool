"""Resolve nominal function aliases where Lean may constrain an expected type."""

from __future__ import annotations

from collections.abc import Callable

from .application_terms import Call, application, placeholder
from .mapped_aliases import identity_type
from .model import Token
from .names import Declaration, Exports
from .operand_types import layouts, match_layout
from .signature_terms import annotated
from .type_terms import ungroup
from .value_scope import ValueScope


def _fixed(scope: ValueScope, env: Exports, term: list[Token]) -> bool:
    """A receiver is elaborated first. A polymorphic prefix call can inherit its result."""
    if term[0].value in {"if", "match", "by", "fun", "λ", "do"}:
        return False
    if term[0].value == "let" or len(term) == 1 or any(t.value == "[" for t in term):
        return True
    if term[0].value == "(" and term[1].value in {"fun", "λ"}:
        return False
    if not (call := application(term)):
        return True
    if scope.operation(call.name, env) == "id":
        return identity_type(scope, env, call, False) is not None
    decl = scope._head(call.name, env)
    if decl.type_arguments and decl.type_arguments.direct_result:
        return False
    return _typed_result(call)


def _typed_result(call: Call) -> bool:
    """A prefix getter may specify its element type by name or under `@`."""
    signature = layouts().get(call.name.removeprefix("_root_."))
    if not signature:
        return True
    args = match_layout(signature, call, None)
    if not args or args.missing:
        return False
    typ = args.result_type(signature)
    return bool(typ and not placeholder(typ))


def _compatible(actual: Declaration, written: Declaration) -> bool:
    if not actual.receiver_type or actual.arity and actual.arity.total or actual.witness:
        return False
    if actual.components and written.components and actual.receiver_type == written.receiver_type:
        field = actual.components[0]
        return bool(field.inputs and field.inputs == written.components[0].inputs)
    return bool(
        actual.inputs and actual.inputs == written.inputs and not actual.deferred_projection
    )


def ascribed(
    scope: ValueScope,
    env: Exports,
    tokens: list[Token],
    written: Declaration,
    resolve: Callable[[list[Token]], Declaration],
) -> Declaration:
    """`show` fixes the type. An ascription can also fill an unsolved result parameter."""
    if not written.receiver_type or not (written.inputs or written.components):
        return written
    term, _ = annotated(tokens)
    if not term or ungroup(tokens)[0].value == "show" or not _fixed(scope, env, term):
        return written
    actual = resolve(term)
    return actual if _compatible(actual, written) else written


def branch_type(scope: ValueScope, values: list[Declaration]) -> Declaration | None:
    """The first resolved function type constrains the remaining arms of a choice."""
    if len(values) < 2 or not values[0].inputs:
        return None
    for item in values:
        if not item.receiver_type or item.witness or item.arity and item.arity.total:
            return None
        if (
            item.inputs != values[0].inputs
            or scope._head(item.receiver_type, None).function_domain != item.inputs
        ):
            return None
    return next((v for v in values if not v.deferred_projection), values[0])
