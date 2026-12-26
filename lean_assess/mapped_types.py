"""Read the type produced by one application of a collection mapper."""

from __future__ import annotations

from .application_terms import Call, application
from .call_values import Value
from .forwarded_inputs import infer_lambda
from .identifiers import canonical
from .input_links import as_value
from .input_roles import function_inputs, lambda_binders, local_inputs
from .model import Token
from .names import Arity, Declaration, Exports, Parameters, Signature
from .signature_terms import annotated, tactic_result
from .specialization import lambda_parts
from .type_terms import ungroup
from .value_scope import ValueScope


def _result(scope: ValueScope, local: Exports, call: Call, supplied: int) -> Parameters:
    if call.explicit or any(len(arg) > 3 and arg[2].value == ":=" for arg in call.args):
        return ()
    decl = scope._head(call.name, local)
    # A written alias such as Rate → Fare can be the entire remaining
    # function. Resolve it in the namespace of the declaration.
    if decl.receiver_type and decl.arity == Arity(supplied, supplied):
        alias = scope._head(decl.receiver_type, None)
        if alias.function_domain:
            return alias.function_domain
    # For a curried function, applying the mapper consumes its first
    # ordinary parameter. The remaining parameters belong to each element.
    slots = tuple(p for p in as_value(decl.inputs) if not p.implicit)
    if any(p.receiver for p in slots):
        return ()
    return slots[supplied:]


def _applied(scope: ValueScope, local: Exports, body: list[Token]) -> Parameters:
    term, typ = annotated(body)
    if typ:
        return function_inputs(scope, typ, local)[0]
    if (tactic := tactic_result(term)) and not tactic[0]:
        term = tactic[1]
    call = application(term)
    return _result(scope, local, call, len(call.args)) if call else ()


def _forwarded(
    scope: ValueScope, local: Exports, fields: list[tuple[str, list[Token]]], body: list[Token]
) -> Parameters:
    slots, visible = local_inputs(scope, fields, local)

    def callee(parts: list[list[Token]], depth: int) -> Value:
        first = parts.pop(0)
        if len(first) != 1 or first[0].kind != "ident":
            return Value()
        name = canonical(first[0].value)
        inputs = _result(scope, visible, Call(name, [], False), 0)
        return Value(Signature(inputs)) if inputs else Value()

    return infer_lambda(scope, visible, slots, body, callee)


def _lambda_result(
    scope: ValueScope, local: Exports, parts: tuple[list[Token], list[Token]], original: Parameters
) -> Parameters:
    head, body = parts
    fields = lambda_binders(head)
    if not fields:
        return ()
    name, _ = fields.pop(0)
    if name != "_":
        local = local | {name: Declaration(False, inputs=original)}
    while nested := lambda_parts(body):
        if not (additional := lambda_binders(nested[0])):
            return ()
        fields.extend(additional)
        body = nested[1]
    if fields:
        return _forwarded(scope, local, fields, body)
    return _applied(scope, local, body)


def mapped_inputs(
    scope: ValueScope, local: Exports, mapper: list[Token], original: Parameters
) -> Parameters:
    """Use the result of the mapper, which may permute or replace all inputs."""
    term = ungroup(mapper)
    if parts := lambda_parts(term):
        return _lambda_result(scope, local, parts, original)
    if len(term) == 2 and term[1].value == "·":
        term = term[:1]
    if len(term) != 1 or term[0].kind != "ident":
        return ()
    name = canonical(term[0].value)
    if name in {"id", "_root_.id"} and scope.operation(name, local) == "id":
        return original
    return _result(scope, local, Call(name, [], False), 1)
