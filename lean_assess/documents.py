"""Recognize Verso document openers after Lean has lexed the header.

Do this before scanning the body as Lean. An unmatched quote in prose
must not consume the program following a bounded document.
"""

from __future__ import annotations

import re
from array import array
from bisect import bisect_right
from dataclasses import replace
from functools import cached_property

from .model import CLOSE, OPEN, Source, Token
from .scoped import document_command

# Verso.Doc.Concrete uses exactly seven colons for a #docs command.
# The scoped verso term supports three through eleven. A longer run
# where a terminator is expected is an error, not a shorter fence.
_MAX = 11
# A list item or block quote can start a code sample. Such a prefix
# never closes one. The backticks' own column determines alignment.
_BLOCK = r"(?P<prefix>(?:> *|(?:[-+*]|[0-9]+[.)]) +)*)(?P<ticks>`{3,})(?P<end> *$)?"
_LINES = re.compile(r"^ *(?:(?P<colons>:{3,})|" + _BLOCK + r")", re.MULTILINE)
_INLINE = re.compile(" *" + _BLOCK, re.MULTILINE)
_SPACE = re.compile(r"[ \n]+")
_FENCE = re.compile(r":{3,11}(?!:)")


def blocks_recovery(tokens: list[Token], opened: int, head: int) -> bool:
    """Only release a verso parenthesis with evidence of a damaged header.

    An ordinary function named verso may be applied to a column-one
    identifier inside parentheses. That identifier is not a command.
    """
    if tokens[opened].value != "(":
        return False
    marker = tokens[opened - 1].value if opened else ""
    if marker in {"#doc", "#docs"}:
        return False
    if marker == "verso":
        # An unmatched group never became a document. Its raw opener
        # consists of a title literal and at least three adjacent colons.
        for i in range(opened + 1, min(opened + 257, head - 2)):
            if tokens[i].value.startswith(('literal:"', "literal:r")):
                left, right = tokens[i + 1 : i + 3]
                if left.value == "::" and left.end == right.start and right.value.startswith(":"):
                    return False
    return True


def _genre_start(tokens: list[Token], close: int) -> int | None:
    """Recognize a parenthesized genre. Bound recovery in incomplete editors."""
    if not close or tokens[close - 1].value in {":=", "=>", "from", ".", ":"}:
        return None
    expected = ["("]
    for j in range(close - 1, max(-1, close - 257), -1):
        word = tokens[j].value
        if word in CLOSE:
            expected.append(CLOSE[word])
        elif word in OPEN:
            if expected.pop() != word:
                return None
            if not expected:
                return j if j + 1 < close else None
    return None


def _header(tokens: list[Token], terminal: bool) -> int | None:
    """Match backwards from the arrow or the opening fence, trivia removed."""
    named = not terminal and tokens[-1].value == ":="
    title = len(tokens) - 1 - int(named)
    if title < 1 or not tokens[title].value.startswith(('literal:"', "literal:r")):
        return None
    if named:
        if title < 2 or tokens[title - 1].kind != "ident":
            return None
        return _marker(tokens, title - 2, "#docs")
    return _marker(tokens, title - 1, "#doc" if terminal else "verso")


def _marker(tokens: list[Token], end: int, marker: str) -> int | None:
    if marker == "verso" and tokens[end].value == marker:
        return end
    if tokens[end].value != ")":
        return None
    start = _genre_start(tokens, end)
    if start and tokens[start - 1].value == marker:
        return start - 1
    return None


class _Fences:
    """Index line delimiters once. A code fence can quote a document closer.

    #docs looks for a raw closing line. The verso term parses its blocks
    first, so a balanced code block inside that term is opaque.
    """

    def __init__(self, text: str):
        self.starts = array("I")
        self.colons = array("I")
        self.skip: dict[int, int] = {}
        self.closers: dict[tuple[int, int], list[int]] = {}
        self.stops: dict[tuple[int, bool], array[int]] = {}
        waiting: dict[tuple[int, int], list[int]] = {}
        for mark in _LINES.finditer(text):
            self.colons.append(len(mark["colons"] or ""))
            if mark["colons"]:
                self.starts.append(mark.start("colons"))
                continue
            here = len(self.starts)
            self.starts.append(mark.start("ticks"))
            # Lean.Doc.Parser closes a code block at the same indentation
            # with exactly the original number of backticks and no payload.
            shape = (mark.start("ticks") - mark.start(), len(mark["ticks"]))
            if not mark["prefix"] and mark["end"] is not None:
                self.closers.setdefault(shape, []).append(self.starts[here])
                for start in waiting.pop(shape, ()):
                    self.skip[start] = here + 1
            waiting.setdefault(shape, []).append(here)

    def after_literal(self, at: int, column: int, ticks: int) -> int:
        """Find a plain closing line for a block starting alongside the colons."""
        stops = self.closers.get((column, ticks))
        if stops and (i := bisect_right(stops, at)) < len(stops):
            return stops[i]
        return at

    def _index(self, width: int, term: bool) -> array[int]:
        # Suffix results keep repeated incomplete openers linear in the
        # marker count. A width mismatch stops the search immediately.
        result = array("I", [0]) * (len(self.starts) + 1)
        for i in reversed(range(len(self.starts))):
            if self.colons[i] >= width:
                if self.colons[i] == width:
                    result[i] = self.starts[i] + width
            elif term and i in self.skip:
                result[i] = result[self.skip[i]]
            else:
                result[i] = result[i + 1]
        return result

    def close(self, at: int, width: int, term: bool) -> int | None:
        key = width, term
        if key not in self.stops:
            self.stops[key] = self._index(width, term)
        return self.stops[key][bisect_right(self.starts, at)] or None


class Documents:
    def __init__(self, source: Source):
        self.source = source
        self.text = source.text

    @cached_property
    def fences(self) -> _Fences:
        return _Fences(self.text)

    def _term_close(self, at: int, width: int) -> int | None:
        column = self.source.at(at)[1]
        if block := _INLINE.match(self.text, at + width):
            indent = self.source.at(block.start("ticks"))[1] - 1
            at = self.fences.after_literal(at, indent, len(block["ticks"]))
        elif (ws := _SPACE.match(self.text, at + width)) and self.source.at(ws.end())[1] < column:
            # An outdented tick cannot open the first code block of this term.
            return None
        return self.fences.close(at, width, term=True)

    def _bounded(self, at: int, marker: str) -> tuple[int, int] | None:
        opening = _FENCE.match(self.text, at)
        if not opening:
            return None
        width = opening.end() - at
        if marker == "#docs" and width != 7:
            return None
        stop = self._term_close(at, width) if marker == "verso" else None
        # Recover at the raw delimiter if a block has no complete wrapper.
        if stop is None:
            stop = self.fences.close(at, width, term=False)
        return (opening.end(), stop) if stop is not None else None

    def consume(self, tokens: list[Token], at: int, grouped: bool) -> tuple[int, int] | None:
        if not tokens:
            return None
        terminal = self.text.startswith("=>", at)
        if terminal and grouped:
            # A #doc term needs end of input. A quotation needs its closing ')'.
            return None
        head = _header(tokens, terminal)
        if head is None or (head and tokens[head - 1].value in {"`", "."}):
            return None
        token = tokens[head]
        region = (at + 2, len(self.text)) if terminal else self._bounded(at, token.value)
        if region:
            kind = "doc_command" if document_command(tokens, head) else "doc_term"
            tokens[head] = replace(token, kind=kind)
        return region
