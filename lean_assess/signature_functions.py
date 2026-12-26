"""Carry the remaining function inputs through local definitions inside types."""

from __future__ import annotations

from .application_terms import Call, application, atoms, placeholder
from .applications import Signature
from .call_values import Value, callback_signature, choice, remaining
from .case_terms import alternatives
from .case_values import declared, subject
from .domain_names import DOMAIN_LIMIT
from .forwarded_inputs import section
from .identifiers import canonical, first_component
from .input_roles import explicit_inputs, lambda_binders, local_inputs
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters
from .prop_types import PropNames
from .signature_terms import annotated
from .specialization import lambda_parts
from .type_arguments import partition_arguments, signature_of
from .type_terms import group_indices, matching_pairs

# The element of each of these containers lives in Type. A lifted proof
# inside the element still gets its own, more specific, argument role.
_CONTAINER_CALLS = {"some", "Option.some", "Option.getD", "List.headD", "List.getD", "Array.getD"}


def _container_parameters(
    scope: PropNames, env: Exports, name: str, decl: Declaration
) -> Parameters:
    if name.removeprefix("_root_.") not in _CONTAINER_CALLS:
        return ()
    if first_component(name) in env or scope._find(name, None):
        return ()
    sig = signature_of(name, decl)
    if not sig:
        return ()
    return tuple(Parameter(p.name, False, p.implicit, defaulted=False) for p in sig.slots)


def container_call(scope: PropNames, env: Exports, term: list[Token]) -> Call | None:
    """Read a grouped or piped lookup as a prefix call on the known receiver."""
    if len(term) < 4 or not any(t.value == "." for t in term):
        return None
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    dot = next((i for i in outer if term[i].value == "."), None)
    if not dot or dot + 1 >= len(term):
        return None
    field = canonical(term[dot + 1].value)
    if field not in {"getD", "headD"}:
        return None
    value = term[: dot - int(term[dot - 1].value == "|>")]
    if not value:
        return None
    owner = subject(scope, env, value).receiver_type.removeprefix("_root_.")
    name = "_root_." + owner + "." + field
    if name[7:] not in _CONTAINER_CALLS or scope._visible(name[7:]):
        return None
    return Call(name, [value, *atoms(term[dot + 2 :])], False)


def typed_callback(
    scope: PropNames, domain: list[Token], env: Exports, header: list[Token] | None = None
) -> Declaration:
    decl = declared(scope, domain, env, header)
    if not any(t.value in {"→", "->", "∀", "forall"} for t in domain):
        return decl
    sig = callback_signature(domain, scope, env)
    return scope._function_alias(decl, sig.inputs) if sig else decl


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
    return decl.inputs or decl.field_inputs or _container_parameters(scope, env, name, decl)


def section_signature(scope: PropNames, env: Exports, term: list[Token]) -> Signature | None:
    def callee(parts: list[list[Token]], depth: int) -> Value:
        first = parts.pop(0)
        if len(first) != 1 or first[0].kind != "ident":
            return Value()
        name = canonical(first[0].value)
        decl = scope._head(name, env)
        slots = parameters(scope, env, name, decl)
        return Value(Signature(slots, decl.witness)) if slots else Value()

    return section(term, callee, 0)


def saved_call(scope: PropNames, env: Exports, tokens: list[Token], depth: int = 0) -> Value:
    """A saved call can itself be a callee in a later index or comparison."""
    if not tokens or len(tokens) > DOMAIN_LIMIT or depth >= 16:
        return Value()
    term, typ = annotated(tokens)
    if typ and not placeholder(typ):
        return Value(callback_signature(typ, scope, env))
    if tokens[0].value == "(" and (sig := section_signature(scope, env, term)):
        return Value(sig)
    return _saved_term(scope, env, term, depth)


def _saved_term(scope: PropNames, env: Exports, term: list[Token], depth: int) -> Value:
    if parts := lambda_parts(term):
        fields = lambda_binders(parts[0])
        slots, _ = local_inputs(scope, fields, env)
        return Value(Signature(slots)) if slots else Value()
    if arms := list(alternatives(term)):
        return choice([saved_call(scope, env, arm.result, depth + 1) for arm in arms])
    if not (call := application(term)):
        return Value()
    return _callee(scope, env, call, depth)


def _callee(scope: PropNames, env: Exports, call: Call, depth: int) -> Value:
    if pair := identity_value(scope, env, call):
        native = saved_call(scope, env, pair[0], depth + 1)
        return remaining(native.signature, pair[1], False) if native.signature else Value()
    decl = scope._head(call.name, env)
    slots = parameters(scope, env, call.name, decl)
    if not slots:
        return Value()
    return remaining(Signature(slots, decl.witness), call.args, call.explicit)


def with_inputs(
    scope: PropNames, decl: Declaration, env: Exports, header: list[Token], value: list[Token]
) -> Declaration:
    if header:
        if params := explicit_inputs(scope, header, env):
            return scope._function_alias(decl, params[0] + decl.inputs)
        return decl
    if sig := saved_call(scope, env, value).signature:
        return scope._function_alias(decl, sig.inputs)
    return decl
