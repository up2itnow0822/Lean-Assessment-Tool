"""Separate named record updates from positional parent constructor arguments."""

from __future__ import annotations

from dataclasses import replace
from typing import NamedTuple

from .identifiers import canonical
from .input_roles import input_shape
from .model import Token
from .names import Declaration, Exports, FieldType, Shape
from .prop_types import PropNames
from .syntax import outer_indices
from .type_terms import matching_pairs, typed_binders

Slot = tuple[str, bool | None, FieldType]


class Parent(NamedTuple):
    label: str
    owner: str
    shape: Shape
    proof: bool


def _parent(term: list[Token], params: Exports, props: PropNames) -> Parent | None:
    label = ""
    if len(term) > 2 and term[1].value == ":":
        label = canonical(term[0].value)
        term = term[2:]
    if (
        len(term) > 3
        and term[1].value == "."
        and term[2].value == "{"
        and (stop := matching_pairs(term).get(2))
    ):
        term = term[:1] + term[stop + 1 :]
    shape = input_shape(props, term, params)
    if not shape:
        return None
    name = canonical(term[0].value)
    owner = props.nominal(name)
    if not owner.startswith("_root_."):
        return None
    return Parent(
        label or "to" + owner.rpartition(".")[2], owner, shape, props.proposition(term, params)
    )


def parent_fields(header: list[Token], params: Exports, props: PropNames) -> list[Parent | None]:
    """Keep an unknown parent in place. It rules out positional matching."""
    if not any(t.value == "extends" for t in header):
        return []
    first = None
    end = len(header) - int(header[-1].value in {"where", ":="})
    result = []
    for i in outer_indices(header):
        word = header[i].value
        if first is None:
            if word == "extends":
                first = i + 1
        elif word == ",":
            result.append(_parent(header[first:i], params, props))
            first = i + 1
            if len(result) >= 256:
                return [None]
    if first is not None:
        result.append(_parent(header[first:end], params, props))
    return result


def _inherited(parent: Parent) -> list[Slot]:
    shape = parent.shape.named or parent.shape
    types = shape.field_types or ("",) * len(shape.fields)
    fields = [(key, role, owner) for (key, role), owner in zip(shape.fields, types, strict=True)]
    fields.append((parent.label, parent.proof, parent.owner))
    return fields


def _labels(parents: list[Parent | None], members: list[Slot]) -> Shape | None:
    """Known inherited labels can agree even when positions are unknown."""
    slots: dict[str, tuple[bool | None, FieldType] | None] = {}
    for parent in parents:
        if not parent:
            continue
        for key, role, owner in _inherited(parent):
            slot = role, owner
            if slots.setdefault(key, slot) != slot:
                slots[key] = None
        if len(slots) > 256:
            return None
    slots.update((key, (role, owner)) for key, role, owner in members)
    return _named(slots)


def _named(slots: dict[str, tuple[bool | None, FieldType] | None]) -> Shape | None:
    """Leave out conflicting inherited fields, keeping owners aligned."""
    if not slots or len(slots) > 256:
        return None
    fields = tuple((key, slot[0]) for key, slot in slots.items() if slot)
    owners = tuple(slot[1] for slot in slots.values() if slot)
    return Shape(fields, constructor=None, field_types=owners if any(owners) else ())


def extended_shape(
    parents: list[Parent | None],
    members: list[Slot],
    header: list[Token],
    constructor: str,
    explicit: bool,
) -> Shape | None:
    """A single explicit structure parent occupies one constructor argument.

    Class parents may be instance arguments. Multiple parents can share fields.
    Neither case supports counting positions from the flattened label list.
    """
    labels = _labels(parents, members)
    if not labels or not explicit or len(parents) != 1 or not (parent := parents[0]):
        return labels
    if any(v.value in {"{", "⦃", "["} for v in header):
        return labels
    names = tuple(canonical(k) for k, _ in typed_binders(header))
    fields = ((parent.label, parent.proof),) + tuple((k, role) for k, role, _ in members)
    owners = (parent.owner,) + tuple(owner for _, _, owner in members)
    return Shape(fields, names, constructor, owners, named=labels)


def bindings(parents: list[Parent | None]) -> Exports:
    """Bring each known label into scope, even if its domain is unavailable.

    Fields are local variables in the child declaration. A projection such
    as Base.Valid has an extra receiver that the variable Valid lacks.
    """
    result: Exports = {}
    unknown = Declaration(False)
    for parent in parents:
        if not parent:
            continue
        domains = dict(parent.shape.domains)
        for label, _, _ in _inherited(parent):
            value = domains.get(label, unknown)
            if label == parent.label:
                value = Declaration(False, receiver_type=parent.owner)
            if result.setdefault(label, value) != value:
                result[label] = unknown
        if len(result) > 256:
            return {}
    return result


def member_domain(decl: Declaration) -> Declaration:
    """Retain role and arity without embedding the whole ancestor graph."""
    inputs = tuple(replace(p, shape=None) for p in decl.field_inputs)
    return Declaration(
        decl.predicate,
        receiver_type=decl.receiver_type,
        data_family=decl.data_family,
        arity=decl.arity,
        inputs=inputs,
        field_inputs=inputs,
    )
