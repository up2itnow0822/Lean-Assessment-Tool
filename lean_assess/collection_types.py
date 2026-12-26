"""Recover homogeneous function signatures before saving a list, array or option."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import Call, application
from .case_terms import separate
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, first_component, parent_name
from .input_links import as_value
from .input_roles import InputScope, explicit_inputs, function_inputs
from .library import LIBRARY
from .mapped_calls import apply_inputs
from .mapped_types import Mapping, mapped_inputs
from .model import Token
from .names import Arity, Declaration, Exports, Parameters
from .sequence_literals import PREFIXES, opener
from .type_arguments import matched_operands
from .type_ascriptions import ascribed_domain, shown_domain
from .type_terms import matching_pairs, result_forms, ungroup
from .value_scope import ValueScope, complete_application, literal_receiver

_CONTAINERS = {"List", "Array", "Option", "Vector", "Subarray"}
_SOME = {"some", "Option.some", "_root_.Option.some"}
_INITIALIZERS = {"(", "[", *PREFIXES, "show"} | _SOME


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


def collection_alias(scope: ValueScope, rhs: list[Token], decl: Declaration) -> Declaration:
    """Keep the nominal namespace of a type abbreviation and the roles inside it."""
    if not 1 <= len(rhs) <= 96 or not decl.data_family:
        return decl
    results = list(result_forms(ungroup(rhs)))
    if len(results) != 1 or not (target := results[0][0]):
        return decl
    owner = scope.nominal(canonical(target[0].value))
    if not (typ := _element_type(target, owner)):
        return decl
    args, _ = function_inputs(scope, typ, {})
    if not args:
        return decl
    if decl.function_domain:
        return replace(decl, function_result=owner, result_element_inputs=args)
    return replace(decl, alias_of=owner, result_element_inputs=args)


def _named_collection(scope: InputScope, local: Exports, decl: Declaration) -> Declaration:
    if not decl.receiver_type or (alias := scope._head(decl.receiver_type, local)).predicate:
        return decl
    if alias.data_family and (inputs := alias.result_element_inputs):
        if alias.function_domain or decl.inputs:
            return replace(decl, result_element_inputs=inputs)
        return replace(decl, components=(Declaration(False, inputs=inputs),))
    return decl


def callable_elements(
    scope: InputScope,
    typ: list[Token],
    local: Exports,
    decl: Declaration,
    header: list[Token] | None = None,
) -> Declaration:
    """Use only a known core receiver and a complete function type."""
    if not typ or len(typ) > 96:
        return decl
    if decl.receiver_type.removeprefix("_root_.") not in _CONTAINERS:
        if len(typ) == 1 and typ[0].kind == "ident" and canonical(typ[0].value) not in local:
            return _named_collection(scope, local, decl)
        return decl
    return _typed_collection(scope, typ, local, decl, header)


def _typed_collection(
    scope: InputScope,
    typ: list[Token],
    local: Exports,
    decl: Declaration,
    header: list[Token] | None,
) -> Declaration:
    """A function may take both named parameters and arrow arguments before returning the collection."""
    direct = _element_type(typ, decl.receiver_type)
    item = direct
    if not item:
        results = list(result_forms(typ))
        if len(results) != 1 or not (item := _element_type(results[0][0], decl.receiver_type)):
            return decl
    if header:
        if not (binding := explicit_inputs(scope, header, local)):
            return decl
        prefix, local = binding
    else:
        prefix = ()
    rest = ()
    if not direct:
        rest, local = function_inputs(scope, typ, local)
    inputs, _ = function_inputs(scope, item, local)
    if not inputs:
        return decl
    if decl.inputs or not direct or header:
        return replace(decl, inputs=decl.inputs or prefix + rest, result_element_inputs=inputs)
    return replace(decl, element_type="", components=(Declaration(False, inputs=inputs),))


def _with_element(
    scope: ValueScope, owner: Declaration, entries: list[list[Token]], local: Exports
) -> Declaration | None:
    for entry in entries:
        head = ungroup(entry)
        explicit = len(head) == 2 and head[0].value == "@"
        if len(head) == 1 + int(explicit) and head[-1].kind == "ident":
            element = scope._head(canonical(head[-1].value), local)
            inputs = as_value(element.inputs, explicit)
        else:
            inputs = Mapping(scope, local, None).read(entry)
        if inputs:
            return replace(owner, data_result=True, components=(Declaration(False, inputs=inputs),))
    return None


def list_value(
    scope: ValueScope, term: list[Token], local: Exports, *, keep_plain: bool = True
) -> Declaration | None:
    if not term or term[0].value not in {"[", *PREFIXES}:
        return None
    if not (owner := literal_receiver(scope, term)):
        return None
    if len(term) <= DOMAIN_LIMIT:
        start = opener(term) + 1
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
    term = ungroup(rhs)
    if rhs[0].value in _INITIALIZERS:
        if domain := ascribed_domain(rhs) or shown_domain(term):
            item = bind(domain, local)
            return item if item.components else None
        if result := _untyped(scope, term, local):
            return result
    return _application(scope, term, local)


def _application(scope: ValueScope, term: list[Token], local: Exports) -> Declaration | None:
    if not term or term[0].kind != "ident" and term[0].value != "@":
        return None
    name = canonical(term[0].value)
    if "." not in name and name not in local and name != "@" and not scope.may_have_inputs(name):
        return None
    if call := application(term):
        decl = scope._head(call.name, local)
        if decl.result_element_inputs or "." in call.name:
            return transformed(scope, local, call, decl)
    return None


def _untyped(scope: ValueScope, term: list[Token], local: Exports) -> Declaration | None:
    if term and term[0].value in _SOME:
        if first_component(term[0].value) in local or scope._visible(term[0].value):
            return None
        return _with_element(
            scope, Declaration(False, receiver_type="_root_.Option"), [term[1:]], local
        )
    return list_value(scope, term, local, keep_plain=False) or _converted(scope, local, term)


def _converted(scope: ValueScope, local: Exports, term: list[Token]) -> Declaration | None:
    """A projection like #[fee].toVector changes the owner but keeps the element."""
    if len(term) < 5 or term[-2].value != "." or term[-1].kind != "ident":
        return None
    owner = list_value(scope, term[:-2], local, keep_plain=False)
    if not owner:
        return None
    method = scope._project(owner, canonical(term[-1].value))
    if not method.element_result or method.inputs:
        return None
    return replace(owner, receiver_type=method.element_result)


_TRANSFORMS = {
    id(decl): ("_root_." + owner, wrapper)
    for owner in _CONTAINERS
    for name, wrapper in (("map", ""), ("filterMap", "Option"), ("flatMap", owner), ("bind", owner))
    if (decl := LIBRARY.declarations.get(owner + "." + name)) and decl.inputs
}


def _source_collection(
    scope: ValueScope,
    local: Exports,
    value: list[Token],
    depth: int,
) -> Declaration | None:
    """Follow the receiver of a prefix call, including an inner map."""
    term = ungroup(value)
    if len(term) == 1 and term[0].kind == "ident":
        return scope._head(canonical(term[0].value), local)
    if depth >= 12 or len(term) > DOMAIN_LIMIT:
        return None
    if call := application(term):
        decl = scope._head(call.name, local)
        if item := transformed(scope, local, call, decl, depth=depth + 1):
            return item
    return _untyped(scope, term, local)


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


def _maker_inputs(
    scope: ValueScope, local: Exports, call: Call, method: Declaration, owner: Declaration | None
) -> Parameters:
    """In dot notation the receiver has already filled its parameter."""
    if owner is not None:
        return scope.method(owner, call.name)
    if (
        "." in call.name
        and any(p.receiver for p in method.inputs)
        and scope._find(call.name, None) is not method
    ):
        return scope.call(call.name, local)
    return method.inputs


def _produced(
    scope: ValueScope,
    local: Exports,
    call: Call,
    method: Declaration,
    owner: Declaration | None,
) -> Declaration | None:
    """A call producing a collection supplies its own arguments before any lookup."""
    slots = _maker_inputs(scope, local, call, method, owner)
    if not slots or complete_application(slots, call.args, call.explicit):
        if not slots and call.args:
            return None
        element = Declaration(False, inputs=method.result_element_inputs)
        target = method.receiver_type
        if target.removeprefix("_root_.") not in _CONTAINERS:
            target = scope._head(target, None).function_result or target
        return Declaration(False, data_result=True, receiver_type=target, components=(element,))
    # A saved partial application can finish later. Keep the element
    # signature separate until the last required input has been supplied.
    if rest := apply_inputs(slots, call):
        count = sum(not p.implicit for p in rest)
        return replace(method, inputs=rest, arity=Arity(count, count))
    return None


def transformed(
    scope: ValueScope,
    local: Exports,
    call: Call,
    method: Declaration,
    owner: Declaration | None = None,
    depth: int = 0,
) -> Declaration | None:
    """Read the element type produced by a fully applied library method."""
    if method.result_element_inputs and not method.data_family:
        return _produced(scope, local, call, method, owner)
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
        owner = _source_collection(scope, local, value, depth)
    elif owner is None:
        owner = scope._head(parent_name(call.name), local)
    inputs = _inputs(owner)
    if mapper:
        inputs = mapped_inputs(scope, local, mapper, inputs, wrapper)
    # A map can produce a non-callable value. The collection type is
    # still known, so a following .getD can be read in its own scope.
    items = (Declaration(False, inputs=inputs),) if inputs else ()
    return Declaration(False, data_result=True, receiver_type=result, components=items)
