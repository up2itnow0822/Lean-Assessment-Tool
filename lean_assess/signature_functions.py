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
    placeholder,
)
from .applications import Signature
from .call_groups import function_alias
from .call_values import (
    UNKNOWN,
    Value,
    callback_signature,
    choice,
    component,
    projections,
    remaining,
    select,
)
from .case_terms import alternatives, separate
from .case_values import declared, introductions, projected, subject
from .domain_names import DOMAIN_LIMIT
from .forwarded_inputs import infer_lambda, section
from .identifiers import canonical
from .input_roles import explicit_inputs, lambda_binders, local_inputs
from .mapped_calls import identity_value
from .mapped_wrappers import available
from .model import Token
from .names import Declaration, Exports, Parameters
from .operand_types import layouts, match_layout
from .prop_types import PropNames
from .recursor_inputs import recursor_signature
from .selected_values import projected_product
from .signature_containers import (
    Access,
    Receiver,
    container_call,
    container_parameters,
    lookup_slots,
    named_projection,
    receiver_for,
    selected_inputs,
)
from .signature_terms import annotated
from .specialization import lambda_parts
from .type_arguments import matched_operands
from .type_terms import Binding, group_indices, local_binding, matching_pairs, ungroup


def typed_callback(
    scope: PropNames, domain: list[Token], env: Exports, header: list[Token] | None = None
) -> Declaration:
    decl = declared(scope, domain, env, header)
    if not any(t.value in {"→", "->", "∀", "forall"} for t in domain):
        return decl
    sig = callback_signature(domain, scope, env)
    return function_alias(decl, sig.inputs) if sig else decl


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
    inputs = infer_lambda(scope, local, slots, body, _resolve(scope, local, depth), depth)
    return Value(Signature(inputs))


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


def _group_head(scope: PropNames, env: Exports, head: list[Token]) -> bool:
    bare = ungroup(head)
    if len(bare) != 1:
        return bool(bare)
    t = bare[0]
    if t.kind != "ident" or "." not in t.value:
        return False
    key = canonical(t.value)
    method = scope._head(key, env)
    return named_projection(t) or (
        any(p.receiver for p in method.inputs) and scope._find(key, None) is not method
    )


def grouped(scope: PropNames, env: Exports, term: list[Token], depth: int = 0) -> Grouped | None:
    """Keep the function expression whole until the caller supplies its arguments."""
    if not 2 <= len(term) <= DOMAIN_LIMIT or depth >= 16:
        return None
    start = int(term[0].value == "@")
    if term[start].value not in {"(", "⟨"} and not any(t.value == "|>" for t in term):
        return _projection(scope, env, term, depth)
    parts = application_groups(term, group_indices(term, matching_pairs(term), 0, len(term)))
    explicit = bool(parts and parts[0][0].value == "@")
    parts = parts[int(explicit) :]
    if len(parts) < 2 or parts[0][0].value not in {"(", "⟨"}:
        return None
    head = parts.pop(0)
    if not _group_head(scope, env, head):
        return None
    fields = projections(head, parts)
    if fields is None:
        return None
    value = select(saved_call(scope, env, head, depth + 1), fields)
    return Grouped(head, value, parts, explicit) if value != UNKNOWN else None


def _projection(scope: PropNames, env: Exports, term: list[Token], depth: int) -> Grouped | None:
    name = canonical(term[int(term[0].value == "@")].value)
    key = name.removeprefix("_root_.")
    if key not in {"Prod.fst", "Prod.snd"}:
        return None
    if not available(scope, env, name):
        return None
    call = application(term)
    match = match_layout(layouts()[key], call, None) if call else None
    if not match or match.missing or not match.rest:
        return None
    receiver = next(a.term for a in match.values if not a.implicit)
    field = projected_product(scope, env, key, match, lambda t: subject(scope, env, t, depth + 1))
    if field and field.inputs:
        value = Value(Signature(field.inputs, field.witness))
    else:
        value = component(saved_call(scope, env, receiver, depth + 1), key.rpartition(".")[2])
    return Grouped(receiver, value, match.rest, False) if value.signature else None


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
    receiver: Receiver | None = None,
) -> Parameters:
    """The result of a lookup can consume its own arguments immediately."""
    if not lookup_slots(slots):
        return slots

    def resolve(value: list[Token]) -> Parameters:
        sig = saved_call(scope, env, value, depth + 1).signature
        return sig.inputs if sig else ()

    matched = matched_operands(slots, call.args, call.explicit)
    source = receiver or receiver_for(scope, env, call.name, slots, [])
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
        # An unchanged function value keeps its written owner. The number
        # of inputs to that value is not the arity returning that owner.
        if (
            decl.receiver_type
            and decl.inputs == sig.inputs
            and not any(p.receiver for p in sig.inputs)
        ):
            return decl
        return function_alias(decl, sig.inputs)
    return decl
