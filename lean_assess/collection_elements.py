"""Follow the declared element types of sequences, including nested containers."""

from __future__ import annotations

from dataclasses import replace

from .identifiers import canonical
from .input_roles import InputScope, explicit_inputs, function_inputs, input_shape
from .model import Token
from .names import Declaration, Exports
from .type_terms import CONTAINERS, element_type, result_forms, ungroup
from .value_scope import ValueScope


def collection_alias(scope: ValueScope, rhs: list[Token], decl: Declaration) -> Declaration:
    """Keep the nominal namespace of a type abbreviation and the roles inside it."""
    if not 1 <= len(rhs) <= 96 or not decl.data_family:
        return decl
    results = list(result_forms(ungroup(rhs)))
    if len(results) != 1 or not (target := results[0][0]):
        return decl
    owner = scope.nominal(canonical(target[0].value))
    if not (typ := element_type(target, owner)):
        return decl
    args, _ = function_inputs(scope, typ, {})
    if not args:
        return decl
    name = _callable_name(scope, typ, {})
    result = replace(decl, result_element_inputs=args, element_type=name)
    if decl.function_domain:
        return replace(result, function_result=owner)
    return replace(result, alias_of=owner)


def _named_collection(scope: InputScope, local: Exports, decl: Declaration) -> Declaration:
    if not decl.receiver_type or (alias := scope._head(decl.receiver_type, local)).predicate:
        return decl
    if alias.data_family and (inputs := alias.result_element_inputs):
        if alias.function_domain or decl.inputs:
            return replace(decl, result_element_inputs=inputs, element_type=alias.element_type)
        item = Declaration(False, inputs=inputs, receiver_type=alias.element_type)
        return replace(decl, components=(item,))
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
    if decl.receiver_type.removeprefix("_root_.") not in CONTAINERS:
        if len(typ) == 1 and typ[0].kind == "ident" and canonical(typ[0].value) not in local:
            return _named_collection(scope, local, decl)
        return decl
    if len(typ) > 1 and typ[0].value.removeprefix("_root_.") in CONTAINERS:
        layout = input_shape(scope, typ, local)
        if layout and layout.sequence:
            decl = replace(decl, value_shape=layout)
    return _typed_collection(scope, typ, local, decl, header)


def _result_element(typ: list[Token], owner: str) -> list[Token]:
    results = list(result_forms(typ))
    return element_type(results[0][0], owner) if len(results) == 1 else []


def _typed_collection(
    scope: InputScope,
    typ: list[Token],
    local: Exports,
    decl: Declaration,
    header: list[Token] | None,
) -> Declaration:
    """A function may take both named parameters and arrow arguments before returning the collection."""
    direct = element_type(typ, decl.receiver_type)
    item = direct or _result_element(typ, decl.receiver_type)
    if not item:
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
        return _value_item(scope, local, decl, direct) if not header else decl
    # A method may belong to the function alias itself, and another with
    # the same name to its result. Retain the defining namespace with the
    # inputs until projection or application decides between the two.
    owner = _callable_name(scope, item, local)
    if decl.inputs or not direct or header:
        return replace(
            decl,
            inputs=decl.inputs or prefix + rest,
            result_element_inputs=inputs,
            element_type=owner,
        )
    component = Declaration(False, inputs=inputs, receiver_type=owner)
    return replace(decl, element_type="", components=(component,))


def _value_item(
    scope: InputScope, local: Exports, decl: Declaration, term: list[Token]
) -> Declaration:
    """Even a non-callable value can have methods with proof inputs."""
    if decl.inputs or not term:
        return decl
    # A known nested layout already retains every field of the inner record.
    if len(term) > 1 and decl.value_shape and decl.value_shape.sequence:
        return decl
    item = _nested_value(scope, local, term)
    return replace(decl, components=(item,)) if item else decl


def _nested_value(scope: InputScope, local: Exports, term: list[Token]) -> Declaration | None:
    # Retain one component per bracket. List (List Mile) needs two
    # selections before it is valid to apply Mile's methods.
    nested = []
    while len(term) > 1 and len(nested) < 16:
        name = canonical(term[0].value)
        if name in local or name.removeprefix("_root_.") not in CONTAINERS:
            return None
        outer = scope.nominal(name)
        term = element_type(term, outer)
        if not term:
            return None
        nested.append(outer)
    if not (owner := _item_name(scope, term, local)):
        return None
    domain = scope._head(owner, None).function_domain if nested else ()
    item = Declaration(False, receiver_type=owner, inputs=domain, data_result=True)
    for container in reversed(nested):
        item = Declaration(False, receiver_type=container, components=(item,), data_result=True)
    return item


def _callable_name(scope: InputScope, term: list[Token], local: Exports) -> str:
    return _item_name(scope, term, local, callable_only=True)


def _item_name(
    scope: InputScope, term: list[Token], local: Exports, *, callable_only: bool = False
) -> str:
    term = ungroup(term)
    if len(term) != 1 or term[0].kind != "ident":
        return ""
    key = canonical(term[0].value)
    if key in local or callable_only and not scope._head(key, local).function_domain:
        return ""
    name = scope.nominal(key)
    return name if name.startswith("_root_.") else ""
