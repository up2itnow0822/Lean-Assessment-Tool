"""Carry written subtype properties through the two sides of a product."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass

from .model import Token
from .prop_types import PropNames
from .records import Projection
from .resolution import BUILTINS
from .type_terms import ARROWS, LOW_PRECEDENCE, group_indices, matching_pairs, result_forms, ungroup


@dataclass(frozen=True, slots=True)
class Pair:
    first: Pair | None = None
    second: Pair | None = None
    property: bool = False


def _carrier(t: list[Token], indices: list[int]) -> list[Token] | None:
    """A missing annotation leaves the carrier unknown but still supplies a property."""
    for i in indices:
        if t[i].value == "/" and t[i + 1].value == "/" and t[i].end == t[i + 1].start:
            return t[3:i] if i > 3 and t[2].value == ":" else []
    return None


def _pair(t: list[Token], props: PropNames, depth: int) -> Pair | None:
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
            return Pair(_pair(t[:i], props, depth + 1), _pair(t[i + 1 :], props, depth + 1))
    if t[0].value == "{" and pairs.get(0) == len(t) - 1:
        carrier = _carrier(t, group_indices(t, pairs, 1, len(t) - 1))
        if carrier is not None:
            return Pair(_pair(carrier, props, depth + 1), property=True)
    name = t[0].value.removeprefix("_root_.")
    if name in {"Fin", "Subtype"} and props.shape(t[0].value) == BUILTINS[name]:
        return Pair(property=True)
    return None


def result_pair(typ: list[Token], props: PropNames) -> Pair | None:
    """Require visible, unambiguous fields and bounds."""
    if len(typ) > 256 or not any(
        t.value.removeprefix("_root_.") in {"×", "{", "Fin", "Subtype"} for t in typ
    ):
        return None
    layouts = {_pair(section, props, 0) for section, _ in result_forms(typ)}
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
        if layout := result_pair(n.tokens[colon + 1 : end], n.scope_at(colon)):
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
    n.argument(first + 1, comma, False)
    n.argument(comma + 1, stop - 1, layout.property)
    if layout.first:
        project_pair(n, first + 1, comma, layout.first)
    if layout.second:
        project_pair(n, comma + 1, stop - 1, layout.second)
