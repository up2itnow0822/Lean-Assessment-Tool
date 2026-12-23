"""Expected data and proof positions for simple Lean structure declarations."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from typing import TYPE_CHECKING

from .model import Token
from .syntax import outer_indices

if TYPE_CHECKING:
    from .nested import Nested


@dataclass(frozen=True)
class Shape:
    fields: tuple[tuple[str, bool], ...]
    implicits: int = 0


BUILTINS = {
    "Fin": Shape((("val", False), ("isLt", True)), 1),
    "Subtype": Shape((("val", False), ("property", True)), 2),
}


def entries(t: list[Token], start: int, end: int) -> Iterator[tuple[int, int]]:
    """Top-level comma-separated or equally indented fields. End is exclusive."""
    if start >= end:
        return
    base = t[start].column
    first = start
    for i in outer_indices(t, start):
        if i >= end:
            break
        if t[i].value in {",", ";"}:
            if first < i:
                yield first, i
            first = i + 1
        elif i > first and t[i].line > t[i - 1].line and t[i].column == base:
            yield first, i
            first = i
    if first < end:
        yield first, end


def _field(n: Nested, start: int, end: int) -> tuple[str, bool] | None:
    t = n.tokens
    if start + 2 >= end or t[start].kind != "ident" or t[start + 1].value != ":":
        return None
    section = t[start + 2 : end]
    at = next((i for i in outer_indices(section) if section[i].value == ":="), len(section))
    proof = n.props.proposition(section[:at], n.binders)
    if at < len(section):
        n.argument(start + 3 + at, end, proof)
    return t[start].value, proof


def register(n: Nested, name: str) -> None:
    """Validate defaults even for structures whose full constructor is unknown."""
    t = n.tokens
    fields = [_field(n, a, b) for a, b in entries(t, n.body, len(t))]
    header = t[: n.body]
    if not fields or None in fields or any(v.value in {"extends", "::"} for v in header):
        return
    if len(fields) > 256 or any(v.value in {"{", "⦃", "["} for v in header):
        return
    # Constructor parameters on a parametric structure may be inferred. Named and
    # positional field syntax still follows the declaration's field order.
    from .prop_types import typed_binders

    count = sum(1 for _ in typed_binders(header))
    n.props.records[name] = Shape(tuple(field for field in fields if field is not None), count)
