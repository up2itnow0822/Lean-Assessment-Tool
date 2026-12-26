"""Follow the declared element types of sequences, including nested containers."""

from __future__ import annotations

from dataclasses import replace

from .case_values import declared
from .identifiers import canonical
from .input_roles import InputScope, explicit_inputs, function_inputs, input_shape
from .model import Token
from .names import Declaration, Exports, Parameters
from .syntax import QUANTIFIERS
from .type_terms import (
    ARROWS,
    CONTAINERS,
    LOW_PRECEDENCE,
    OUTER_TYPE_OPERATORS,
    atoms,
    element_type,
    group_indices,
    matching_pairs,
    result_forms,
    ungroup,
)
from .value_scope import ValueScope


def collection_alias(scope: ValueScope, rhs: list[Token], decl: Declaration) -> Declaration:
    """Keep the nominal namespace of a type abbreviation and the roles inside it."""
    if not 1 <= len(rhs) <= 96:
        return decl
    term = ungroup(rhs)
    if parts := _product_parts(scope, term, {}):
        fields = tuple(declared(scope, t, {}) for t in parts)
        return replace(decl, alias_of="_root_.Prod", components=fields, data_family=True)
    if not decl.data_family:
        return decl
    results = list(result_forms(term))
    if len(results) != 1 or not (target := results[0][0]):
        return decl
    # A function ending in Option Bool is not itself an option.
    if not decl.function_domain and len(target) < len(term):
        return decl
    return _container_alias(scope, target, decl)


def _container_alias(scope: ValueScope, target: list[Token], decl: Declaration) -> Declaration:
    owner = scope.nominal(canonical(target[0].value))
    if not (typ := element_type(target, owner)):
        return decl
    args, _ = function_inputs(scope, typ, {})
    if not args:
        if not decl.function_domain and (item := _nested_value(scope, {}, typ)):
            return replace(decl, alias_of=owner, components=(item,))
        return decl
    name = _callable_name(scope, typ, {})
    result = replace(decl, result_element_inputs=args, element_type=name)
    if decl.function_domain:
        return replace(result, function_result=owner)
    return replace(result, alias_of=owner)


def _named_collection(scope: ValueScope, local: Exports, decl: Declaration) -> Declaration:
    if not decl.receiver_type or (alias := scope._head(decl.receiver_type, local)).predicate:
        return decl
    if alias.data_family and (inputs := alias.result_element_inputs):
        if alias.function_domain or decl.inputs:
            return replace(decl, result_element_inputs=inputs, element_type=alias.element_type)
        item = Declaration(False, inputs=inputs, receiver_type=alias.element_type)
        return replace(decl, components=(item,))
    if alias.data_family and alias.alias_of:
        for _ in range(12):
            if alias.components:
                return replace(decl, components=alias.components, data_result=True)
            if not alias.alias_of:
                break
            alias = scope._head(alias.alias_of, None)
    return decl


def _infix_product(scope: ValueScope, typ: list[Token]) -> list[list[Token]]:
    """Split a product at its first outer ×. A → B × C is a function."""
    if not any(t.value == "×" for t in typ) or scope.operator_override("×"):
        return []
    outer = group_indices(typ, matching_pairs(typ), 0, len(typ))
    if any(
        typ[i].value in ARROWS | LOW_PRECEDENCE | OUTER_TYPE_OPERATORS | QUANTIFIERS for i in outer
    ):
        return []
    split = next((i for i in outer if typ[i].value == "×"), 0)
    if not split or split + 1 >= len(typ) or typ[split + 1].value == "'":
        return []
    return [typ[:split], typ[split + 1 :]]


def _product_parts(scope: ValueScope, typ: list[Token], local: Exports) -> list[list[Token]]:
    if len(typ) < 3:
        return []
    if parts := _infix_product(scope, typ):
        return parts
    name = canonical(typ[0].value)
    if name not in {"Prod", "_root_.Prod"}:
        return []
    if scope._head(name, local) is not scope._head("_root_.Prod", None):
        return []
    parts = atoms(typ[1:])
    return parts if len(parts) == 2 else []


def _product(
    scope: ValueScope, typ: list[Token], local: Exports, decl: Declaration
) -> Declaration | None:
    """Keep a function's own arguments ahead of the pair it returns."""
    if not any(t.value in {"×", "Prod", "_root_.Prod"} for t in typ):
        return None
    if any(t.value in ARROWS or t.value in QUANTIFIERS for t in typ):
        results = list(result_forms(typ))
        if len(results) != 1:
            return None
        result = results[0][0]
        if len(result) < len(typ):
            _, local = function_inputs(scope, typ, local)
            typ = result
    if not (parts := _product_parts(scope, typ, local)):
        return None
    return replace(
        decl,
        receiver_type="_root_.Prod",
        data_result=True,
        components=tuple(declared(scope, t, local) for t in parts),
        value_shape=input_shape(scope, typ, local),
    )


def callable_elements(
    scope: ValueScope,
    typ: list[Token],
    local: Exports,
    decl: Declaration,
    header: list[Token] | None = None,
) -> Declaration:
    """Use only a known core receiver and a complete function type."""
    if not typ or len(typ) > 96:
        return decl
    if product := _product(scope, typ, local, decl):
        return product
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
    scope: ValueScope,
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
    parameters = decl.inputs or prefix + rest
    producer = bool(decl.inputs or not direct or header)
    if not inputs:
        return _value_item(scope, local, item, decl, parameters, producer)
    # A method may belong to the function alias itself, and another with
    # the same name to its result. Retain the defining namespace with the
    # inputs until projection or application decides between the two.
    owner = _callable_name(scope, item, local)
    if producer:
        return replace(
            decl,
            inputs=parameters,
            result_element_inputs=inputs,
            element_type=owner,
        )
    component = Declaration(False, inputs=inputs, receiver_type=owner)
    return replace(decl, element_type="", components=(component,))


def _value_item(
    scope: ValueScope,
    local: Exports,
    item: list[Token],
    decl: Declaration,
    parameters: Parameters,
    producer: bool,
) -> Declaration:
    """Preserve function fields even if a record layout describes the product."""
    product_only = producer or len(item) > 1 and _record_layout(decl)
    if value := _nested_value(scope, local, item, product_only=product_only):
        return replace(decl, inputs=parameters, components=(value,))
    return decl


def _record_layout(decl: Declaration) -> bool:
    """A nominal Vector leaf records its structure but omits its element type."""
    layout = decl.value_shape
    while layout and layout.sequence:
        _, field = layout.sequence
        if isinstance(field, str):
            return field.removeprefix("_root_.") not in CONTAINERS
        layout = field
    return bool(layout)


def _nested_value(
    scope: ValueScope, local: Exports, term: list[Token], *, product_only: bool = False
) -> Declaration | None:
    # Retain one component per bracket. List (List Mile) needs two
    # selections before it is valid to apply Mile's methods.
    nested = []
    while len(term) > 1 and len(nested) < 16:
        if _product_parts(scope, term, local):
            break
        name = canonical(term[0].value)
        if name in local or name.removeprefix("_root_.") not in CONTAINERS:
            return None
        outer = scope.nominal(name)
        term = element_type(term, outer)
        if not term:
            return None
        nested.append(outer)
    if not (item := _leaf(scope, local, term, bool(nested), product_only)):
        return None
    for container in reversed(nested):
        item = Declaration(False, receiver_type=container, components=(item,), data_result=True)
    return item


def _leaf(
    scope: ValueScope, local: Exports, term: list[Token], nested: bool, product_only: bool
) -> Declaration | None:
    """A product keeps each component's own method namespace and argument roles."""
    if _product_parts(scope, term, local):
        return declared(scope, term, local)
    if not (owner := _item_name(scope, term, local)):
        return None
    alias = scope._head(owner, None)
    if alias.data_family and alias.components:
        return declared(scope, term, local)
    if product_only:
        return None
    domain = alias.function_domain if nested else ()
    return Declaration(False, receiver_type=owner, inputs=domain, data_result=True)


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
