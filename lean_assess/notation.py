"""Recognize complete local syntax with literal punctuation and atomic arguments."""

from __future__ import annotations

from collections.abc import Iterator

from .lexer import CLOSE, OPEN
from .model import Token, Unit

PUNCTUATION = set(OPEN) | set(CLOSE) | {",", ";"}
ATOMS = {"num", "ident", "str", "char"}


def _literal(t: Token) -> str:
    if t.value.startswith('literal:"') and t.value.endswith('"'):
        return t.value.removeprefix('literal:"')[:-1].strip()
    return ""


def _form(tokens: list[Token]) -> list[str] | None:
    # Deliberately exclude repetitions, parser combinators, precedence and
    # arbitrary terms. Only finite forms with unambiguous token widths qualify.
    if not 5 <= len(tokens) <= 20 or [t.value for t in tokens[-2:]] != [":", "term"]:
        return None
    parts = []
    for t in tokens[2:-2]:
        if t.value in ATOMS:
            parts.append(t.value)
        elif (symbol := _literal(t)) in PUNCTUATION:
            parts.append(symbol)
        else:
            return None
    return parts if PUNCTUATION.intersection(parts) else None


def _accepts(part: str, t: Token) -> bool:
    if part == "num":
        return t.kind == "number" and (
            "." not in t.value and (t.value.startswith("0x") or "e" not in t.value.lower())
        )
    if part == "ident":
        return t.kind == "ident"
    if part == "str":
        return t.value.startswith('literal:"')
    if part == "char":
        return t.value.startswith("literal:'")
    return part == t.value


class Notation:
    """File-local declarations affect later commands only. Overloads stay conservative."""

    def __init__(self):
        self.forms: dict[str, list[str] | None] = {}

    def register(self, unit: Unit) -> None:
        tokens = unit.tokens
        if len(tokens) < 2 or tokens[0].value != "syntax":
            return
        head = _literal(tokens[1])
        if not head.endswith("%") or not head[:-1].isidentifier():
            return
        key = head[:-1]
        self.forms[key] = None if key in self.forms else _form(tokens)

    def _end(self, tokens: list[Token], i: int) -> int:
        parts = self.forms.get(tokens[i].value)
        if not parts or i + 2 + len(parts) > len(tokens):
            return i
        if tokens[i + 1].value != "%" or tokens[i].end != tokens[i + 1].start:
            return i
        if all(_accepts(part, tokens[j]) for j, part in enumerate(parts, start=i + 2)):
            return i + 2 + len(parts)
        return i

    def ordinary(self, tokens: list[Token]) -> Iterator[Token]:
        """Omit complete grammar atoms from delimiter checks only. All other rules see them."""
        if not self.forms:
            yield from tokens
            return
        i = 0
        while i < len(tokens):
            end = self._end(tokens, i)
            if end == i:
                yield tokens[i]
                i += 1
            else:
                i = end
