"""Resolve nominal function aliases where Lean may constrain an expected type."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import Call, application, applied_lambda, placeholder
from .model import Token
from .names import Declaration, Exports, TypeArguments, member_owners
from .operand_types import layouts, match_layout
from .type_arguments import matched_operands
from .type_ascriptions import ascribed_domain
from .type_terms import ungroup
from .value_scope import ValueScope


def named_result(scope: ValueScope, fn: Declaration, count: int) -> Declaration | None:
    """A function's own arguments must all be supplied before its result is selected."""
    if not fn.receiver_type or (fn.arity.total if fn.arity else 0) != count:
        return None
    domain = scope._head(fn.receiver_type, None).function_domain
    if not domain:
        if fn.witness or fn.predicate or fn.data_family or fn.inputs and not fn.arity:
            return None
        if not fn.receiver_type.startswith("_root_."):
            return None
        return Declaration(
            False,
            receiver_type=fn.receiver_type,
            data_result=True,
            components=fn.components,
            value_shape=fn.value_shape,
        )
    return Declaration(False, inputs=domain, receiver_type=fn.receiver_type, data_result=True)


def explicit_alias(scope: ValueScope, local: Exports, typ: list[Token]) -> Declaration | None:
    """A written function alias fixes the namespace even if the stored value used another."""
    if not typ or len(typ) > 96:
        return None
    return named_result(scope, scope.binding(ungroup(typ), local), 0)


def identity_type(scope: ValueScope, env: Exports, call: Call, partial: bool) -> Declaration | None:
    """An explicit type parameter on id supplies its result, even with a reducible alias."""
    if not call.args or scope.operation(call.name, env) != "id":
        return None
    signature = layouts()["id"]
    matched = match_layout(signature, call, None)
    if not matched or matched.rest or matched.missing != ([1] if partial else []):
        return None
    return explicit_alias(scope, env, matched.result_type(signature))


def given_type(
    scope: ValueScope, env: Exports, call: Call, sig: TypeArguments
) -> Declaration | None:
    """A supplied type argument fixes the result of a polymorphic identity."""
    for slot, term in matched_operands(sig.slots, call.args, call.explicit):
        if slot.name == sig.direct_result and not placeholder(term):
            return explicit_alias(scope, env, term)
    return None


def _fixed(scope: ValueScope, env: Exports, term: list[Token]) -> bool:
    """A receiver is elaborated first. A polymorphic prefix call can inherit its result."""
    if term[0].value in {"if", "match", "by", "fun", "λ", "do"}:
        return False
    if term[0].value == "let" or len(term) == 1 or any(t.value == "[" for t in term):
        return True
    if term[0].value == "(" and term[1].value in {"fun", "λ"}:
        args = applied_lambda(term, scope.notation.argument)
        return bool(args and all(typ and not placeholder(typ) for _, typ, _ in args[0]))
    if not (call := application(term)):
        return True
    return _fixed_call(scope, env, call)


def _fixed_call(scope: ValueScope, env: Exports, call: Call) -> bool:
    if scope.operation(call.name, env) == "id":
        return identity_type(scope, env, call, False) is not None
    decl = scope._head(call.name, env)
    if decl.type_arguments and decl.type_arguments.direct_result:
        return given_type(scope, env, call, decl.type_arguments) is not None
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


def related(scope: ValueScope, actual: str, written: str) -> bool:
    """Only follow declared abbreviations. A coercion to a different type can change the result."""
    if not actual or not written or actual == written:
        return False
    left = set(member_owners(scope._find, actual))
    return not left.isdisjoint(member_owners(scope._find, written))


def _matching_items(scope: ValueScope, field: Declaration, target: Declaration) -> bool:
    if field.inputs:
        return field.inputs == target.inputs
    return related(scope, field.receiver_type, target.receiver_type)


def _compatible(scope: ValueScope, actual: Declaration, written: Declaration) -> bool:
    if not actual.receiver_type or actual.arity and actual.arity.total or actual.witness:
        return False
    if actual.components and written.components and actual.receiver_type == written.receiver_type:
        return _matching_items(scope, actual.components[0], written.components[0])
    if actual.deferred_projection or actual.inputs != written.inputs:
        return False
    return bool(actual.inputs) or related(scope, actual.receiver_type, written.receiver_type)


def ascribed(
    scope: ValueScope,
    env: Exports,
    tokens: list[Token],
    written: Declaration,
    resolve: Callable[[list[Token]], Declaration],
) -> Declaration:
    """`show` fixes the type. An ascription can also fill an unsolved result parameter."""
    if not written.receiver_type or written.witness or written.predicate:
        return written
    typ = ascribed_domain(tokens)
    if not typ:
        return written
    term = ungroup(tokens)[: -len(typ) - 1]
    inner = ungroup(term)
    if not inner or not _fixed(scope, env, inner):
        return written
    actual = resolve(term)
    return actual if _compatible(scope, actual, written) else written


def branch_value(tokens: list[Token], value: Declaration) -> Declaration:
    """A tactic producing an arm is elaborated after the expected result is known."""
    term = ungroup(tokens)
    if term and term[0].value == "by" and value.receiver_type and not value.witness:
        return replace(value, deferred_projection="method")
    return value


def _chosen(values: list[Declaration]) -> Declaration:
    """A fallback has already constrained the element when the other arm is read."""
    return min(
        values, key=lambda v: {"method": 2, "parameter": 1}.get(v.deferred_projection or "", 0)
    )


def branch_type(scope: ValueScope, values: list[Declaration]) -> Declaration | None:
    """The first resolved function type constrains the remaining arms of a choice."""
    if len(values) < 2:
        return None
    if not values[0].inputs:
        return _abbreviations(scope, values)
    for item in values:
        if not item.receiver_type or item.witness or item.arity and item.arity.total:
            return None
        if (
            item.inputs != values[0].inputs
            or scope._head(item.receiver_type, None).function_domain != item.inputs
        ):
            return None
    return _chosen(values)


def _abbreviations(scope: ValueScope, values: list[Declaration]) -> Declaration | None:
    """Related scalar aliases have no arrow signature to compare."""
    first = values[0]
    if not first.receiver_type or all(v.receiver_type == first.receiver_type for v in values):
        return None
    for item in values:
        if item.inputs or item.witness or item.predicate or item.arity and item.arity.total:
            return None
        if item.receiver_type != first.receiver_type and not related(
            scope, item.receiver_type, first.receiver_type
        ):
            return None
    return _chosen(values)
