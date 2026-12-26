"""Recover homogeneous function signatures before saving a list, array or option."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .case_terms import separate
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, first_component
from .input_roles import InputScope, function_inputs
from .model import Token
from .names import Declaration, Exports
from .type_ascriptions import ascribed_domain, shown_domain
from .type_terms import matching_pairs, ungroup
from .value_scope import ValueScope, literal_receiver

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
    if not (item := _element_type(typ, decl.receiver_type)):
        return decl
    inputs, _ = function_inputs(scope, item, local)
    if not inputs:
        return decl
    return replace(decl, element_type="", components=(Declaration(False, inputs=inputs),))


def _with_element(
    scope: ValueScope, owner: Declaration, entries: list[list[Token]], local: Exports
) -> Declaration | None:
    for entry in entries:
        head = ungroup(entry)
        if len(head) != 1 or head[0].kind != "ident":
            continue
        element = scope._head(canonical(head[0].value), local)
        if element.inputs:
            return replace(
                owner, data_result=True, components=(Declaration(False, inputs=element.inputs),)
            )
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
    if not 2 <= len(rhs) <= DOMAIN_LIMIT or rhs[0].value not in _INITIALIZERS:
        return None
    term = ungroup(rhs)
    local = env or {}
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
