"""Recover homogeneous function signatures before saving a list, array or option."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import Call, application
from .case_terms import separate
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, first_component, parent_name
from .input_links import as_value
from .input_roles import InputScope, function_inputs
from .library import LIBRARY
from .mapped_types import mapped_inputs
from .model import Token
from .names import Declaration, Exports, Parameters
from .type_arguments import matched_operands
from .type_ascriptions import ascribed_domain, shown_domain
from .type_terms import matching_pairs, result_forms, ungroup
from .value_scope import ValueScope, complete_application, literal_receiver

_CONTAINERS = {"List", "Array", "Option", "Vector", "Subarray"}
_SOME = {"some", "Option.some", "_root_.Option.some"}
_INITIALIZERS = {"(", "[", "#", "show"} | _SOME


def _element_type(typ: list[Token], owner: str) -> list[Token]:
    if not 2 <= len(typ) <= 96:
        return []
    name = typ[0].value.removeprefix("_root_.")
    if name not in _CONTAINERS or owner != "_root_." + name:
        return []
    end = matching_pairs(typ).get(1, 1)
    # Only Vector has another argument after its element type.
    if (name == "Vector") != (end + 1 < len(typ)):
        return []
    return ungroup(typ[1 : end + 1])


def callable_elements(
    scope: InputScope, typ: list[Token], local: Exports, decl: Declaration
) -> Declaration:
    """Use only a known core receiver and a complete function type."""
    if len(typ) > 96 or decl.receiver_type.removeprefix("_root_.") not in _CONTAINERS:
        return decl
    if not (item := _element_type(typ, decl.receiver_type)):
        results = list(result_forms(typ))
        if len(results) != 1 or not (item := _element_type(results[0][0], decl.receiver_type)):
            return decl
        inputs, _ = function_inputs(scope, item, local)
        return replace(decl, result_element_inputs=inputs) if inputs else decl
    inputs, _ = function_inputs(scope, item, local)
    if not inputs:
        return decl
    if decl.inputs:
        return replace(decl, result_element_inputs=inputs)
    return replace(decl, element_type="", components=(Declaration(False, inputs=inputs),))


def _with_element(
    scope: ValueScope, owner: Declaration, entries: list[list[Token]], local: Exports
) -> Declaration | None:
    for entry in entries:
        head = ungroup(entry)
        explicit = len(head) == 2 and head[0].value == "@"
        if len(head) != 1 + int(explicit) or head[-1].kind != "ident":
            continue
        element = scope._head(canonical(head[-1].value), local)
        if inputs := as_value(element.inputs, explicit):
            return replace(owner, data_result=True, components=(Declaration(False, inputs=inputs),))
    return None


def list_value(
    scope: ValueScope, term: list[Token], local: Exports, *, keep_plain: bool = True
) -> Declaration | None:
    if not term or term[0].value not in {"#", "["}:
        return None
    if not (owner := literal_receiver(scope, term)):
        return None
    if len(term) <= DOMAIN_LIMIT:
        start = 2 if term[0].value == "#" else 1
        if result := _with_element(scope, owner, separate(term[start:-1]), local):
            return result
    return replace(owner, data_result=True) if keep_plain else None


def collection_value(
    scope: ValueScope,
    rhs: list[Token],
    env: Exports | None,
    bind: Callable[[list[Token], Exports], Declaration],
) -> Declaration | None:
    """Preserve a known element signature before a collection is saved."""
    if not 1 <= len(rhs) <= DOMAIN_LIMIT:
        return None
    local = env or {}
    if rhs[0].value not in _INITIALIZERS:
        if rhs[0].kind == "ident" and "." in rhs[0].value and (call := application(rhs)):
            return transformed(scope, local, call, scope._head(call.name, local))
        return None
    term = ungroup(rhs)
    if domain := ascribed_domain(rhs) or shown_domain(term):
        item = bind(domain, local)
        return item if item.components else None
    return _untyped(scope, term, local)


def _untyped(scope: ValueScope, term: list[Token], local: Exports) -> Declaration | None:
    if term and term[0].value in _SOME:
        if first_component(term[0].value) in local or scope._visible(term[0].value):
            return None
        return _with_element(
            scope, Declaration(False, receiver_type="_root_.Option"), [term[1:]], local
        )
    return list_value(scope, term, local, keep_plain=False)


_TRANSFORMS = {
    id(decl): ("_root_." + owner, wrapper)
    for owner in _CONTAINERS
    for name, wrapper in (("map", ""), ("filterMap", "Option"), ("flatMap", owner), ("bind", owner))
    if (decl := LIBRARY.declarations.get(owner + "." + name)) and decl.inputs
}


def _named_or_literal(scope: ValueScope, local: Exports, value: list[Token]) -> Declaration | None:
    term = ungroup(value)
    if len(term) == 1 and term[0].kind == "ident":
        return scope._head(canonical(term[0].value), local)
    return list_value(scope, term, local)


def _unary_input(call: Call, method: Declaration) -> list[Token] | None:
    if method.receiver_type and not method.components and len(call.args) == 1 and not call.explicit:
        return call.args[0]
    return None


def _receiver(
    scope: ValueScope,
    local: Exports,
    call: Call,
    method: Declaration,
    owner: Declaration | None,
) -> tuple[list[Token], list[Token]] | None:
    """Resolve the receiver and any type-changing mapper separately."""
    slots = scope.call(call.name, local) if owner is None else scope.method(owner, call.name)
    if not slots:
        value = _unary_input(call, method)
        return (value, []) if value else None
    if not complete_application(slots, call.args, call.explicit):
        return None
    matched = list(matched_operands(slots, call.args, call.explicit))
    value = next((arg for p, arg in matched if p.receiver), [])
    if method.element_result:
        return value, []
    mapper = next((arg for p, arg in matched if not p.implicit and not p.receiver), [])
    return (value, mapper) if mapper else None


def _inputs(owner: Declaration | None) -> Parameters:
    return owner.components[0].inputs if owner and owner.components else ()


def transformed(
    scope: ValueScope,
    local: Exports,
    call: Call,
    method: Declaration,
    owner: Declaration | None = None,
) -> Declaration | None:
    """Read the element type produced by a fully applied library method."""
    result, wrapper = _TRANSFORMS.get(id(method), (method.element_result, ""))
    if not result:
        return None
    if method.receiver_type and not call.args and method.components:
        return Declaration(
            False, data_result=True, receiver_type=result, components=method.components
        )
    if not (parts := _receiver(scope, local, call, method, owner)):
        return None
    value, mapper = parts
    if value:
        owner = _named_or_literal(scope, local, value)
    elif owner is None:
        owner = scope._head(parent_name(call.name), local)
    inputs = _inputs(owner)
    if mapper:
        inputs = mapped_inputs(scope, local, mapper, inputs, wrapper)
    # A map can produce a non-callable value. The collection type is
    # still known, so a following .getD can be read in its own scope.
    items = (Declaration(False, inputs=inputs),) if inputs else ()
    return Declaration(False, data_result=True, receiver_type=result, components=items)
