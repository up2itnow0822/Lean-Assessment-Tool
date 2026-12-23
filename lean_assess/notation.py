"""Recognize complete local syntax with literal punctuation and atomic arguments."""

from __future__ import annotations

from collections.abc import Callable, Iterator

from .lexer import CLOSE, OPEN, lex
from .model import Source, Token, Unit
from .syntax import Command
from .type_terms import matching_pairs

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


# A slot must cover a non-empty term. Fixed tokens come from the declaration,
# never from an untrusted parser or macro expansion.
Pattern = tuple[str | None, ...]
OPERATORS = {"infix", "infixl", "infixr", "notation", "prefix", "postfix"}


def _parts(tokens: list[Token]) -> tuple[Pattern, list[str]]:
    parts: list[str | None] = []
    names = []
    for t in tokens:
        if t.kind == "ident":
            names.append(t.value)
            parts.append(None)
        elif (symbol := _literal(t)) and len(symbol) <= 32:
            fragment = lex(Source("", symbol))
            if fragment.errors or fragment.comments or not fragment.tokens:
                return (), []
            parts.extend(item.value for item in fragment.tokens)
        else:
            return (), []
    return tuple(parts), names


def _pattern(lhs: list[Token]) -> tuple[Pattern, list[str]]:
    i = 2 if len(lhs) > 2 and lhs[0].value == ":" else 0
    pairs = matching_pairs(lhs)
    while i in pairs and lhs[i].value == "(" and lhs[i + 1].value in {"priority", "name"}:
        i = pairs[i] + 1
    return _parts(lhs[i:])


def _expansion(kind: str, lhs: list[Token], rhs: list[Token]) -> tuple[Pattern, str]:
    parts, names = _pattern(lhs)
    if not parts or len(parts) > 24:
        return (), ""
    if kind != "notation":
        if names:
            return (), ""
        if kind != "prefix":
            parts = (None, *parts)
        if kind != "postfix":
            parts = (*parts, None)
    if not rhs or rhs[0].kind != "ident" or rhs[0].value in names:
        return parts, ""
    # A direct application must use exactly the declared holes. A more
    # complex expansion can change the result sort, even with the same head.
    if sorted(t.value for t in rhs[1:]) != sorted(names):
        return parts, ""
    return parts, rhs[0].value


def _match(pattern: Pattern, tokens: list[Token], pairs: dict[int, int]) -> bool:
    i = 0
    for j, atom in enumerate(pattern):
        if i == len(tokens):
            return False
        if atom is None:
            if j + 1 == len(pattern):
                return True
            start = i
            while i < len(tokens) and tokens[i].value != pattern[j + 1]:
                i = pairs.get(i, i) + 1
            if i == start:
                return False
        elif tokens[i].value != atom:
            return False
        else:
            i += 1
    return i == len(tokens)


class Judgments:
    """File-local notation whose declared expansion is a direct application."""

    def __init__(self):
        self.forms: dict[str, dict[int, tuple[Pattern, bool]]] = {}
        self.locals: dict[int, list[tuple[str, int]]] = {}

    def _close(self, depth: int) -> None:
        for previous in tuple(self.locals):
            if previous <= depth:
                continue
            for marker, offset in self.locals.pop(previous):
                del self.forms[marker][offset]
                if not self.forms[marker]:
                    del self.forms[marker]

    def update(self, cmd: Command, depth: int, known: Callable[[str], bool]) -> None:
        if cmd.kind == "end":
            self._close(depth)
        if cmd.kind not in OPERATORS or len(cmd.tokens) > 64:
            return
        self._register(cmd, depth, known)

    def _register(self, cmd: Command, depth: int, known: Callable[[str], bool]) -> None:
        rest = cmd.rest
        split = next((i for i, t in enumerate(rest) if t.value == "=>"), None)
        if split is None:
            return
        pattern, head = _expansion(cmd.kind, rest[:split], rest[split + 1 :])
        marker = next((p for p in pattern if p is not None), "")
        if not marker or marker in PUNCTUATION:
            return
        result = bool(head) and known(head)
        self.forms.setdefault(marker, {})[cmd.keyword.start] = (pattern, result)
        if cmd.modifiers.intersection({"local", "scoped"}):
            self.locals.setdefault(depth, []).append((marker, cmd.keyword.start))

    def classify(self, tokens: list[Token], tail: list[str]) -> bool | None:
        if not self.forms:
            return None
        # Only consider visible top-level notation. A predicate nested in a
        # data type argument cannot turn that type into a proposition.
        markers = self.forms.keys() & set(tail)
        if len(markers) != 1:
            return False if markers else None
        forms = self.forms[markers.pop()]
        if len(forms) != 1:
            return False
        pattern, result = next(iter(forms.values()))
        if not _match(pattern, tokens, matching_pairs(tokens)):
            return None
        return result
