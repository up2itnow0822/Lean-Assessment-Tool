"""Expected data and proof positions for simple Lean structure declarations."""

from __future__ import annotations

from collections.abc import Iterator
from typing import Protocol

from .model import Token
from .names import Exports
from .prop_types import PropNames, Shape
from .syntax import Command, outer_indices
from .type_terms import typed_binders


class Projection(Protocol):
    tokens: list[Token]
    pairs: dict[int, int]
    body: int
    props: PropNames
    binders: Exports

    def argument(self, first: int, end: int, proof: bool) -> None: ...
    def hide(self, a: int, b: int) -> None: ...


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


def _fields(tokens: list[Token], body: int) -> Iterator[tuple[int, int]]:
    """The constructor name and :: can have a different indentation than the fields."""
    first = body
    if first < len(tokens) and tokens[first].value in {"private", "protected", "public"}:
        first += 1
    if first + 1 < len(tokens) and tokens[first + 1].value == "::":
        body = first + 2
    yield from entries(tokens, body, len(tokens))


def _field(n: Projection, start: int, end: int) -> tuple[str, bool] | None:
    t = n.tokens
    if start + 2 >= end or t[start].kind != "ident" or t[start + 1].value != ":":
        return None
    section = t[start + 2 : end]
    at = next((i for i in outer_indices(section) if section[i].value == ":="), len(section))
    proof = n.props.proposition(section[:at], n.binders)
    if at < len(section):
        n.argument(start + 3 + at, end, proof)
    return t[start].value, proof


def register(n: Projection, name: str) -> None:
    """Validate defaults even for structures whose full constructor is unknown."""
    t = n.tokens
    fields = [_field(n, a, b) for a, b in _fields(t, n.body)]
    header = t[: n.body]
    if not fields or None in fields or any(v.value in {"extends", "::"} for v in header):
        return
    if len(fields) > 256 or any(v.value in {"{", "⦃", "["} for v in header):
        return
    # Constructor parameters on a parametric structure may be inferred. Named and
    # positional field syntax still follows the declaration's field order.
    count = sum(1 for _ in typed_binders(header))
    n.props.records[name] = Shape(tuple(field for field in fields if field is not None), count)


def _proof_field(tokens: list[Token], parameters: Exports, props: PropNames) -> bool:
    """Proof fields may have their own explicit or implicit parameters."""
    if not tokens or tokens[0].kind != "ident":
        return False
    colon = None
    end = len(tokens)
    for i in outer_indices(tokens):
        if tokens[i].value == ":":
            if colon is not None:
                return False
            colon = i
        elif tokens[i].value == ":=":
            end = i
            break
    if colon is None:
        return False
    local = props.binders(tokens[:colon])
    return props.proposition(tokens[colon + 1 : end], parameters | local)


def inferred_proof_record(cmd: Command, typ: list[Token], body: int, props: PropNames) -> bool:
    """Lean infers Prop for a nonempty record of proofs unless a sort is specified."""
    if typ or cmd.kind not in {"structure", "class"} or body >= len(cmd.tokens):
        return False
    header = cmd.tokens[:body]
    if header[-1].value != "where" or any(t.value in {"extends", "inductive"} for t in header):
        return False
    parameters = props.binders(header)
    fields = list(_fields(cmd.tokens, body))
    if not fields or len(fields) > 256:
        return False
    return all(_proof_field(cmd.tokens[a:b], parameters, props) for a, b in fields)
