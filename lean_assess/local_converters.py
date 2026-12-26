"""Resolve a converter bound before a call and a callback supplied by a pipe."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import application, placeholder
from .identifiers import canonical, first_component
from .input_roles import function_inputs, lambda_binders
from .model import Token
from .names import Arity, Declaration, Exports, Parameter
from .specialization import callback_parts
from .type_terms import arrow_domains, ungroup
from .value_constraints import explicit_alias, identity_type
from .value_scope import ValueScope


def _declared(scope: ValueScope, env: Exports, typ: list[Token]) -> Declaration | None:
    if not arrow_domains(typ):
        return explicit_alias(scope, env, typ)
    value = scope.typed_value(typ, env)
    inputs, _ = function_inputs(scope, typ, env)
    if not inputs or not value.arity or value.witness or value.predicate:
        return None
    return replace(value, inputs=inputs)


def _local_function(scope: ValueScope, env: Exports, rhs: list[Token]) -> Declaration | None:
    """A local copy of a converter still takes the original function's parameters."""
    term = ungroup(rhs)
    if len(term) != 1 or term[0].kind != "ident":
        return None
    key = canonical(term[0].value)
    if first_component(key) in env and key not in env:
        return None
    fn = env.get(key) or scope._find(key, None)
    return (
        fn
        if fn and fn.arity and fn.arity.total and not (fn.predicate or fn.witness or fn.data_family)
        else None
    )


def _unary(name: str, result: Declaration | None) -> Declaration | None:
    """A saved unary function still needs its argument before its result can be selected."""
    if not result or not result.receiver_type or result.witness:
        return None
    return Declaration(
        False,
        receiver_type=result.receiver_type,
        inputs=(Parameter(name, False),),
        arity=Arity(1, 1),
    )


def converter(
    scope: ValueScope,
    env: Exports,
    domain: list[Token],
    rhs: list[Token],
    read: Callable[[Exports, list[Token]], Declaration | None],
) -> Declaration | None:
    """Keep the function's own signature until application to the mapped element."""
    if domain:
        return _declared(scope, env, domain)
    if fn := _local_function(scope, env, rhs):
        return fn
    if (call := application(rhs)) and (typed := identity_type(scope, env, call, True)):
        return _unary("a", typed)
    if not (parts := callback_parts(rhs)):
        return read(env, rhs)
    fields = lambda_binders(parts[0])
    if len(fields) != 1:
        return None
    name, typ = fields[0]
    if not typ or placeholder(typ) or not (owner := explicit_alias(scope, env, typ)):
        return None
    return _unary(name, read(env | {name: owner}, parts[1]))
