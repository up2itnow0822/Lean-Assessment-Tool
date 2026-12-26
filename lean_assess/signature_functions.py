"""Carry the remaining function inputs through local definitions inside types."""

from __future__ import annotations

from collections.abc import Callable
from typing import NamedTuple

from .application_terms import (
    Call,
    Inputs,
    application,
    application_groups,
    applied_lambda,
    atoms,
    placeholder,
)
from .applications import Signature
from .call_groups import function_alias
from .call_values import UNKNOWN, Value, callback_signature, choice, component, remaining
from .case_terms import alternatives, separate
from .case_values import declared, introductions, projected, subject
from .domain_names import DOMAIN_LIMIT, local_indices
from .forwarded_inputs import Forwarded, section
from .identifiers import canonical, first_component
from .input_roles import explicit_inputs, lambda_binders, local_inputs
from .model import Token
from .names import Declaration, Exports, Parameters
from .prop_types import PropNames
from .recursor_inputs import recursor_signature
from .signature_containers import (
    Access,
    container_call,
    container_parameters,
    lookup_slots,
    receiver_for,
    selected_inputs,
)
from .signature_terms import annotated
from .specialization import lambda_parts
from .type_arguments import matched_operands, partition_arguments
from .type_terms import Binding, group_indices, local_binding, matching_pairs, ungroup


def typed_callback(
    scope: PropNames, domain: list[Token], env: Exports, header: list[Token] | None = None
) -> Declaration:
    decl = declared(scope, domain, env, header)
    if not any(t.value in {"→", "->", "∀", "forall"} for t in domain):
        return decl
    sig = callback_signature(domain, scope, env)
    return function_alias(decl, sig.inputs) if sig else decl


def identity_value(
    scope: PropNames, local: Exports, call: Call
) -> tuple[list[Token], list[list[Token]]] | None:
    if call.name not in {"id", "_root_.id"} or scope.operation(call.name, local) != "id":
        return None
    named, args = partition_arguments(call.args)
    if call.explicit and "α" not in named:
        next(args, None)
    named.pop("α", None)
    value = named.pop("a", None) or next(args, [])
    return (value, list(args)) if value and not named else None


def parameters(scope: PropNames, env: Exports, name: str, decl: Declaration) -> Parameters:
    # A direct projection takes a record, while a dot access already supplied it.
    if "." in name and (decl.field_inputs or any(p.receiver for p in decl.inputs)):
        return scope.call(name, env)
    return decl.inputs or decl.field_inputs or container_parameters(scope, env, name, decl)


def _resolve(
    scope: PropNames, env: Exports, level: int
) -> Callable[[list[list[Token]], int], Value]:
    def callee(parts: list[list[Token]], depth: int) -> Value:
        first = parts.pop(0)
        if len(first) != 1:
            return saved_call(scope, env, first, level + 1)
        if first[0].kind != "ident":
            return Value()
        name = canonical(first[0].value)
        decl = scope._head(name, env)
        slots = parameters(scope, env, name, decl)
        return Value(Signature(slots, decl.witness)) if slots else Value()

    return callee


def _lambda(
    scope: PropNames, env: Exports, parts: tuple[list[Token], list[Token]], depth: int
) -> Value:
    header, body = parts
    fields = lambda_binders(header)
    while nested := lambda_parts(body):
        fields.extend(lambda_binders(nested[0]))
        body = nested[1]
    slots, local = local_inputs(scope, fields, env)
    if not slots:
        return Value()
    hidden = {body[i].start for i in local_indices(body, matching_pairs(body))}

    def bound(t: Token) -> bool:
        return t.kind == "ident" and t.start not in hidden

    def identity(t: Token) -> bool:
        name = canonical(t.value)
        return name in {"id", "_root_.id"} and scope.operation(name, local) == "id"

    forward = Forwarded(bound, identity, _resolve(scope, local, depth))
    return Value(Signature(forward.infer(slots, body, depth)))


def _let(scope: PropNames, env: Exports, binding: Binding, depth: int) -> Value:
    name, header, typ, rhs, body = binding
    if not name:
        return Value()
    inner = scope.helper_binders(header, env)
    if typ and not placeholder(typ):
        decl = typed_callback(scope, typ, inner, header)
    else:
        decl = subject(scope, inner, rhs)
        if value := saved_call(scope, inner, rhs, depth + 1).signature:
            decl = function_alias(decl, value.inputs)
    if header and (params := explicit_inputs(scope, header, env)):
        decl = function_alias(decl, params[0] + decl.inputs)
    return saved_call(scope, env | {name: decl}, body, depth + 1)


class Grouped(NamedTuple):
    term: list[Token]
    value: Value
    args: list[list[Token]]
    explicit: bool


def grouped(scope: PropNames, env: Exports, term: list[Token], depth: int = 0) -> Grouped | None:
    """Keep the function expression whole until the caller supplies its arguments."""
    if len(term) < 2 or len(term) > DOMAIN_LIMIT or depth >= 16:
        return None
    if term[0].value not in {"(", "⟨", "@"} and not any(t.value == "|>" for t in term):
        return _projection(scope, env, term, depth)
    parts = application_groups(term, group_indices(term, matching_pairs(term), 0, len(term)))
    explicit = bool(parts and parts[0][0].value == "@")
    parts = parts[int(explicit) :]
    if len(parts) < 2 or parts[0][0].value not in {"(", "⟨"}:
        return None
    head = parts.pop(0)
    if len(ungroup(head)) <= 1:
        return None
    value = _select(saved_call(scope, env, head, depth + 1), parts)
    return Grouped(head, value, parts, explicit) if value != UNKNOWN else None


def _select(value: Value, parts: list[list[Token]]) -> Value:
    while len(parts) >= 2 and parts[0][0].value == ".":
        value = component(value, canonical(parts[1][0].value))
        del parts[:2]
    return value


def _projection(scope: PropNames, env: Exports, term: list[Token], depth: int) -> Grouped | None:
    name = canonical(term[0].value)
    if len(term) > 3 and name in env and term[1].value == "." and term[2].value in {"1", "2"}:
        target = projected(scope, env, term[:3])
        if target and target.inputs:
            value = Value(Signature(target.inputs, target.witness))
            return Grouped(term[:3], value, atoms(term[3:]), False)
    if name.removeprefix("_root_.") not in {"Prod.fst", "Prod.snd"}:
        return None
    if first_component(name) in env or scope._find(name, None):
        return None
    args = atoms(term[1:])
    if len(args) < 2:
        return None
    receiver = args.pop(0)
    value = component(saved_call(scope, env, receiver, depth + 1), name.rpartition(".")[2])
    return Grouped(receiver, value, args, False) if value.signature else None


def saved_call(scope: PropNames, env: Exports, tokens: list[Token], depth: int = 0) -> Value:
    """A saved call can itself be a callee in a later index or comparison."""
    if not tokens or len(tokens) > DOMAIN_LIMIT or depth >= 16:
        return Value()
    term, typ = annotated(tokens)
    if typ and not placeholder(typ):
        return Value(callback_signature(typ, scope, env))
    if tokens[0].value == "(" and (sig := section(term, _resolve(scope, env, depth), depth)):
        return Value(sig)
    return _saved_term(scope, env, term, depth)


def _applied(scope: PropNames, env: Exports, call: tuple[Inputs, list[Token]], depth: int) -> Value:
    inputs, body = call
    local = env.copy()
    for name, typ, arg in inputs:
        if typ and not placeholder(typ):
            local[name] = typed_callback(scope, typ, local)
        else:
            item = subject(scope, env, arg)
            if value := saved_call(scope, env, arg, depth + 1).signature:
                item = function_alias(item, value.inputs)
            local[name] = item
    return saved_call(scope, local, body, depth + 1)


def _saved_term(scope: PropNames, env: Exports, term: list[Token], depth: int) -> Value:
    if parts := lambda_parts(term):
        return _lambda(scope, env, parts, depth)
    if call := applied_lambda(term, scope.notation.argument):
        return _applied(scope, env, call, depth)
    if (binding := local_binding(term)) and binding[0]:
        return _let(scope, env, binding, depth)
    if arms := list(alternatives(term)):
        return choice(
            [
                saved_call(scope, env | introductions(arm, scope, env), arm.result, depth + 1)
                for arm in arms
            ]
        )
    if item := grouped(scope, env, term, depth):
        if not item.args:
            return item.value
        if item.value.signature:
            return remaining(item.value.signature, item.args, item.explicit)
    return _plain_value(scope, env, term, depth)


def returned_inputs(
    scope: PropNames,
    env: Exports,
    slots: Parameters,
    call: Call,
    depth: int = 0,
    receiver: list[Token] | None = None,
) -> Parameters:
    """The result of a lookup can consume its own arguments immediately."""
    if not lookup_slots(slots):
        return slots

    def resolve(value: list[Token]) -> Parameters:
        sig = saved_call(scope, env, value, depth + 1).signature
        return sig.inputs if sig else ()

    matched = matched_operands(slots, call.args, call.explicit)
    source = receiver_for(scope, env, call.name, slots, receiver or [])
    target = selected_inputs(scope, env, slots, matched, source, resolve)
    return slots + target


def access_inputs(scope: PropNames, env: Exports, access: Access, depth: int = 0) -> Parameters:
    return returned_inputs(
        scope, env, access.slots, Call("", access.args, False), depth, access.receiver
    )


def _plain_value(scope: PropNames, env: Exports, term: list[Token], depth: int) -> Value:
    if len(term) > 1 and term[0].value == "⟨" and matching_pairs(term).get(0) == len(term) - 1:
        term = term[1:-1]
    if len(items := separate(term)) > 1:
        return Value(fields=tuple(saved_call(scope, env, item, depth + 1) for item in items))
    if access := container_call(scope, env, term):
        slots = access_inputs(scope, env, access, depth)
        return remaining(Signature(slots), access.args, False)
    if (field := projected(scope, env, term)) and field.inputs:
        return remaining(Signature(field.inputs, field.witness), [], False)
    if not (call := application(term)):
        return Value()
    return _callee(scope, env, call, depth)


def _callee(scope: PropNames, env: Exports, call: Call, depth: int) -> Value:
    if pair := identity_value(scope, env, call):
        native = saved_call(scope, env, pair[0], depth + 1)
        return remaining(native.signature, pair[1], False) if native.signature else Value()
    if recursor := recursor_signature(scope, env, call):
        return remaining(recursor, call.args, call.explicit)
    decl = scope._head(call.name, env)
    slots = parameters(scope, env, call.name, decl)
    if not slots:
        return Value()
    slots = returned_inputs(scope, env, slots, call, depth)
    return remaining(Signature(slots, decl.witness), call.args, call.explicit)


def with_inputs(
    scope: PropNames, decl: Declaration, env: Exports, header: list[Token], value: list[Token]
) -> Declaration:
    if header:
        if params := explicit_inputs(scope, header, env):
            return function_alias(decl, params[0] + decl.inputs)
        return decl
    if sig := saved_call(scope, env, value).signature:
        return function_alias(decl, sig.inputs)
    return decl
