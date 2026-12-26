"""Carry written subtype properties through the two sides of a product."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass

from .constructor_types import written_carrier
from .library import BUILTINS
from .model import Token
from .names import Exports
from .prop_types import PropNames
from .records import Projection
from .type_terms import (
    ARROWS,
    LOW_PRECEDENCE,
    group_indices,
    matching_pairs,
    result_forms,
    ungroup,
)


@dataclass(frozen=True, slots=True)
class Pair:
    first: Pair | None = None
    second: Pair | None = None
    property: bool = False
    first_proof: bool = False


def _pair(t: list[Token], props: PropNames, local: Exports, depth: int) -> Pair | None:
    if depth >= 16:
        return None
    t = ungroup(t)
    if not t:
        return None
    pairs = matching_pairs(t)
    outer = group_indices(t, pairs, 0, len(t))
    if any(t[i].value in ARROWS | LOW_PRECEDENCE | {"⊕", "⟶"} for i in outer):
        return None
    for i in outer:
        if t[i].value == "×":
            return Pair(
                _pair(t[:i], props, local, depth + 1), _pair(t[i + 1 :], props, local, depth + 1)
            )
    return _bounded(t, props, local, depth)


def _bounded(t: list[Token], props: PropNames, local: Exports, depth: int) -> Pair | None:
    """Read both roles of a directly written subtype or finite index."""
    if (carrier := written_carrier(t)) is not None and (
        t[0].value == "{" or props.shape(t[0].value) == BUILTINS["Subtype"]
    ):
        proof = bool(carrier) and props.role(carrier, local) is True
        return Pair(_pair(carrier, props, local, depth + 1), property=True, first_proof=proof)
    name = t[0].value.removeprefix("_root_.")
    if name in {"Fin", "Subtype"} and props.shape(t[0].value) == BUILTINS[name]:
        return Pair(property=True)
    return None


def result_pair(typ: list[Token], props: PropNames, local: Exports) -> Pair | None:
    """Require visible, unambiguous fields and bounds."""
    if len(typ) > 256 or not any(
        t.value.removeprefix("_root_.") in {"×", "{", "Fin", "Subtype"} for t in typ
    ):
        return None
    layouts = {_pair(section, props, local, 0) for section, _ in result_forms(typ)}
    layout = layouts.pop() if len(layouts) == 1 else None
    return layout if layout and (layout.property or layout.first or layout.second) else None


def ascribed_pairs(n: Projection) -> Iterator[tuple[int, int, Pair]]:
    """Use the type written on a complete value, including inside an argument."""
    starts = {"⟨", "(", "if", "bif", "match", "by", "show", "fun", "λ"}
    for left, end in n.pairs.items():
        if left < n.body or n.tokens[left].value != "(" or end - left < 5:
            continue
        begin = left + 1
        if n.tokens[begin].value not in starts:
            continue
        # Skip grouped children. Only the last outer colon can mark the
        # type, since a conditional can introduce its own hypothesis.
        outer = group_indices(n.tokens, n.pairs, begin, end)
        colon = next((i for i in reversed(outer) if n.tokens[i].value == ":"), None)
        if colon is None or end - colon > 257:
            continue
        if layout := result_pair(n.tokens[colon + 1 : end], n.scope_at(colon), n.binders):
            yield begin, colon, layout


def _separator(n: Projection, first: int, end: int) -> int | None:
    comma = None
    while first < end:
        if n.tokens[first].value == ",":
            if comma is not None:
                return None
            comma = first
        first = n.pairs.get(first, first) + 1
    return comma


def _peel(n: Projection, first: int, stop: int) -> tuple[int, int]:
    while first < stop and n.tokens[first].value == "(" and n.pairs.get(first) == stop - 1:
        if _separator(n, first + 1, stop - 1) is not None:
            break
        first += 1
        stop -= 1
    return first, stop


def project_pair(n: Projection, first: int, stop: int, layout: Pair) -> None:
    """Require both fields and a complete child term before following it."""
    first, stop = _peel(n, first, stop)
    if first >= stop or n.pairs.get(first) != stop - 1:
        return
    opener = n.tokens[first].value
    if opener != "⟨" and (opener != "(" or layout.property):
        return
    comma = _separator(n, first + 1, stop - 1)
    if comma is None or comma <= first + 1 or comma >= stop - 2:
        return
    n.argument(first + 1, comma, layout.first_proof)
    n.argument(comma + 1, stop - 1, layout.property)
    if layout.first:
        project_pair(n, first + 1, comma, layout.first)
    if layout.second:
        project_pair(n, comma + 1, stop - 1, layout.second)
