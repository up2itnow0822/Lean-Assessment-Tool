"""Separate a named function's own namespace from those of its results."""

from __future__ import annotations

from dataclasses import replace

from .application_terms import Call, application
from .call_groups import function_alias, partial_inputs
from .identifiers import canonical, first_component
from .input_links import linked
from .input_roles import function_domain
from .model import Token
from .names import Arity, Declaration, Exports, Parameter, Parameters
from .specialization import arity
from .type_terms import codomain, is_predicate_type, ungroup
from .value_scope import ValueScope, complete_application


def _function_result(scope: ValueScope, term: list[Token]) -> str:
    if len(term) == 1 and term[0].kind == "ident":
        return scope._resolve(canonical(term[0].value)).function_result
    target = codomain(term)
    if len(target) != 1:
        return ""
    name = scope.nominal(canonical(target[0]))
    return name if name.startswith("_root_.") else ""


def alias_signature(scope: ValueScope, rhs: list[Token], decl: Declaration) -> Declaration:
    """Keep predicate types separate from aliases for the functions themselves."""
    term = ungroup(rhs)
    if term and term[-1].value in {"Prop", "0"} and is_predicate_type(term):
        return replace(decl, predicate_domain=arity([], term))
    bare = term[1:] if len(term) == 2 and term[0].value == "@" else term
    if (
        len(bare) == 1
        and bare[0].kind == "ident"
        and (domain := scope._resolve(canonical(bare[0].value)).predicate_domain)
    ):
        return replace(decl, predicate_domain=domain)
    if inputs := function_domain(scope, term):
        return replace(
            decl,
            function_domain=inputs,
            function_result=_function_result(scope, term),
            data_family=True,
            arity=Arity(0, 0),
        )
    return function_alias(decl, partial_inputs(scope, term))


def _prefix(decl: Declaration) -> Parameters | None:
    """Separate the declared parameters from an already expanded result type."""
    if not decl.arity and not decl.inputs:
        # A partial environment may know the result's name but have
        # lost the arrow before it. Do not drop the first result input.
        return None
    count = decl.arity.total if decl.arity else 0
    if count == 0:
        return ()
    if not decl.inputs:
        # An explicit arrow in a local binder may give us only its arity.
        return (Parameter("_", None),) * count if count <= 96 else None
    for i, slot in enumerate(decl.inputs):
        count -= int(not slot.implicit)
        if not count:
            return decl.inputs[: i + 1]
    return None


def callable_inputs(scope: ValueScope, decl: Declaration) -> Parameters:
    """Include arguments supplied to any named function returned by the call."""
    if any(p.receiver for p in decl.inputs):
        return ()
    if (
        not decl.receiver_type
        or not (alias := scope._head(decl.receiver_type, None)).function_domain
    ):
        return decl.inputs
    slots = _prefix(decl)
    if slots is None:
        return decl.inputs
    for _ in range(16):
        slots += alias.function_domain
        if not alias.function_result:
            return slots
        alias = scope._head(alias.function_result, None)
        if not alias.function_domain:
            return slots
    return ()


def called_alias(scope: ValueScope, decl: Declaration, call: Call) -> Declaration | None:
    """After one application the receiver can still be another function.

    For make : Nat → Meter and Meter := Nat → Nat, make 1 has Meter
    methods while make 1 2 has Nat methods. Neither selects make itself.
    """
    if not decl.receiver_type:
        return None
    owner = decl.receiver_type
    alias = scope._head(owner, None)
    if not alias.function_domain:
        return None
    consumed = _prefix(decl)
    if consumed is None:
        return Declaration(False)
    for _ in range(16):
        if (not consumed and not call.args) or complete_application(
            consumed, call.args, call.explicit
        ):
            return Declaration(
                False, receiver_type=owner, data_result=True, inputs=alias.function_domain
            )
        if not alias.function_domain or not alias.function_result:
            break
        consumed += alias.function_domain
        owner = alias.function_result
        alias = scope._head(owner, None)
    return Declaration(False)


def bound_method(decl: Declaration) -> Declaration | None:
    """Drop a supplied dot receiver, keeping the arity before the result alias."""
    if not decl.receiver_type or decl.predicate or decl.witness:
        return None
    if not any(slot.receiver for slot in decl.inputs):
        return None
    slots = tuple(slot for slot in linked(decl.inputs) if not slot.receiver)
    shape = decl.arity
    if shape and shape.total:
        shape = Arity(max(0, shape.required - 1), shape.total - 1)
    return replace(decl, inputs=slots, arity=shape)


def method_value(scope: ValueScope, decl: Declaration, call: Call) -> Declaration | None:
    """A method can return another callable, even when no more arguments are written."""
    if not (bound := bound_method(decl)):
        return None
    if not call.args and bound.arity and bound.arity.required:
        return bound
    if result := called_alias(scope, bound, call):
        return result
    if (
        not bound.inputs
        and not call.args
        or complete_application(bound.inputs, call.args, call.explicit)
    ):
        return replace(bound, arity=None, inputs=(), data_result=True)
    return None


def dot_result(
    scope: ValueScope, env: Exports, call: Call, decl: Declaration
) -> Declaration | None:
    """Distinguish a method from the full declaration named in prefix notation."""
    if "." not in call.name or not decl.receiver_type or call.explicit:
        return None
    if first_component(call.name) not in env and scope._find(call.name, None) is decl:
        return None
    return method_value(scope, decl, call)


def applied_local(scope: ValueScope, rhs: list[Token], local: Exports | None) -> Declaration | None:
    """Keep the result type when a local application is saved for a later dot."""
    if not local or not 1 <= len(rhs) <= 96 or first_component(rhs[0].value) not in local:
        return None
    if not (call := application(rhs)) or not call.args:
        return None
    head = scope._head(call.name, local)
    called = dot_result(scope, local, call, head) or called_alias(scope, head, call)
    return called if called and called.receiver_type else None
