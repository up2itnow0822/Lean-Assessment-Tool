"""Capture dependencies before a named or partial application can remove binders."""

from __future__ import annotations

from dataclasses import replace

from .names import InputLinks, Parameter, Parameters, Uses


def _positions(used: Uses, visible: dict[str, InputLinks]) -> frozenset[int]:
    """Take a retained optParam from its binder's scope, even after shadowing."""
    slots = {visible[key].slot for key in used.names if key in visible}
    for key in used.retained:
        if source := visible.get(key):
            slots.update(source.initializer)
    return frozenset(slots)


def linked(inputs: Parameters) -> Parameters:
    """Number slots once on the intact signature, before supplying a receiver or value."""
    if any(p.links for p in inputs) or not any(p.depends_on or p.initializer.names for p in inputs):
        return inputs
    visible: dict[str, InputLinks] = {}
    result = []
    for i, p in enumerate(inputs):
        links = InputLinks(i, _positions(p.domain, visible), _positions(p.initializer, visible))
        if p.name != "_":
            visible[p.name] = links
        result.append(replace(p, links=links))
    return tuple(result)


def _substitute(slots: frozenset[int], defaults: dict[int, frozenset[int]]) -> frozenset[int]:
    if slots.isdisjoint(defaults):
        return slots
    return frozenset(value for slot in slots for value in defaults.get(slot, (slot,)))


def as_value(inputs: Parameters, explicit: bool = False) -> Parameters:
    """Saving a function substitutes each omitted default through all later types.

    For (n : Nat) (k : Nat := n) (ok : @Eq Nat k k), saving the
    ordinary function changes the last domain to @Eq Nat n n.
    Explicit @ keeps every slot, with k still independent of n.
    """
    if explicit or not any(p.defaulted for p in inputs):
        return inputs
    defaults: dict[int, frozenset[int]] = {}
    result: list[Parameter] = []
    for p in linked(inputs):
        links = p.links
        if p.defaulted:
            if links:
                defaults[links.slot] = _substitute(links.initializer, defaults)
            continue
        if links and defaults:
            domain = _substitute(links.domain, defaults)
            p = replace(p, links=links._replace(domain=domain))
        result.append(p)
    return tuple(result)
