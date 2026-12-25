"""Lean identifier spelling and the default token table, independent of command parsing."""

from __future__ import annotations

import re
import unicodedata
from collections.abc import Iterator
from pathlib import Path

from .model import Token

# Only a bare unquoted occurrence is a token. Its spelling in a qualified name can be legal.
KEYWORDS = frozenset(
    Path(__file__).with_name("keywords.txt").read_text(encoding="utf-8").splitlines()
)
_PLAIN_COMPONENT = re.compile(r"«([^«».]+)»")


def canonical(name: str) -> str:
    """Equivalent quoting is optional. A literal dot inside a component stays quoted."""
    return _PLAIN_COMPONENT.sub(r"\1", name) if "«" in name else name


def _after_priority(tokens: list[Token], start: int) -> int:
    """Return the end of a parenthesized instance priority, including nested arithmetic."""
    if [t.value for t in tokens[start : start + 3]] != ["(", "priority", ":="]:
        return start
    depth = 1
    for i in range(start + 3, len(tokens)):
        if tokens[i].value == "(":
            depth += 1
        elif tokens[i].value == ")":
            depth -= 1
            if not depth:
                return i + 1
    return len(tokens)


def declaration_slot(tokens: list[Token], head: int) -> int:
    """Find the position of a potential name after compound keywords and priorities."""
    kind, slot = tokens[head].value, head + 1
    if kind == "class" and slot < len(tokens) and tokens[slot].value in {"inductive", "abbrev"}:
        slot += 1
    elif kind == "instance":
        slot = _after_priority(tokens, slot)
    return slot


def declaration_token(tokens: list[Token], head: int) -> Token | None:
    """Locate a written name in a command that can introduce one."""
    slot = declaration_slot(tokens, head)
    if slot >= len(tokens) or tokens[slot].kind != "ident":
        return None
    if tokens[head].value == "unif_hint" and tokens[slot].value == "where":
        return None
    return tokens[slot]


def first_component(name: str) -> str:
    """Unqualified receiver or identifier, retaining literal quoted periods."""
    if name.startswith("«") and (end := name.find("»")) >= 0:
        return name[: end + 1]
    return name.partition(".")[0]


def components(name: str) -> Iterator[str]:
    """Read one namespace component per frame, retaining quoted dots."""
    start = 0
    while start < len(name):
        part = first_component(name[start:])
        yield part
        start += len(part) + 1


def parent_name(name: str) -> str:
    if name.endswith("»") and "«" in name:
        name = name[: name.rfind("«")]
    return name.rpartition(".")[0]


def _letterlike(c: str) -> bool:
    # Lean accepts letter-like symbols such as ℃, including in a dotted
    # component. Keep the source scanner tolerant of other mathematical letters.
    return (
        "\u03ca" <= c <= "\u03fb"
        or "\u1f00" <= c <= "\u1ffe"
        or "\u2100" <= c <= "\u214f"
        or "\U0001d49c" <= c <= "\U0001d7ff"
    )


def identifier_start(c: str) -> bool:
    return c.isalpha() or c in "_«" or _letterlike(c)


def identifier_continue(c: str) -> bool:
    return (
        c.isalnum()
        or c in "_'!?"
        or _letterlike(c)
        or unicodedata.category(c) in {"Mn", "Mc", "Lm"}
    )
