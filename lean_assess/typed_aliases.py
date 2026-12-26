"""Separate a named function's own namespace from those of its results."""

from __future__ import annotations

from dataclasses import replace

from .application_terms import Call
from .call_groups import function_alias, partial_inputs
from .identifiers import canonical
from .input_roles import function_domain
from .model import Token
from .names import Arity, Declaration, Parameter, Parameters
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
        if complete_application(consumed, call.args, call.explicit):
            return Declaration(
                False, receiver_type=owner, data_result=True, inputs=alias.function_domain
            )
        if not alias.function_domain or not alias.function_result:
            break
        consumed += alias.function_domain
        owner = alias.function_result
        alias = scope._head(owner, None)
    return Declaration(False)
