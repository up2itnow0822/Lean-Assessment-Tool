"""Recognize the module header before looking for general Lean commands."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .identifiers import KEYWORDS
from .model import Token

# Lean.Parser.Module.updateTokens adds three identifier-like words to the
# initial table. Only unquoted, unqualified occurrences are reserved.
RESERVED = KEYWORDS | {"all", "module", "prelude"}


class HeaderPart(NamedTuple):
    start: int
    head: int
    end: int
    name: Token | None = None


def _after(tokens: list[Token], pos: int, word: str) -> int:
    return pos + 1 if pos < len(tokens) and tokens[pos].value == word else pos


def _import(tokens: list[Token], start: int) -> HeaderPart | None:
    # Speculate on modifiers together. A following public or meta definition
    # needs the original modifiers when it starts the module body.
    head = _after(tokens, _after(tokens, start, "public"), "meta")
    if head == len(tokens) or tokens[head].value != "import":
        return None
    pos = _after(tokens, head + 1, "all")
    if pos == len(tokens):
        return None
    name = tokens[pos]
    if name.kind != "ident" or name.value.startswith("#") or name.value in RESERVED:
        return None
    return HeaderPart(start, head, pos + 1, name)


def header_parts(tokens: list[Token]) -> Iterator[HeaderPart]:
    """Consume one name per import. Comments and line breaks do not delimit names."""
    pos = 0
    for word in ("module", "prelude"):
        if pos < len(tokens) and tokens[pos].value == word:
            yield HeaderPart(pos, pos, pos + 1)
            pos += 1
    while part := _import(tokens, pos):
        yield part
        pos = part.end
