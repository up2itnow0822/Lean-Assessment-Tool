"""Lean identifier spelling and the default token table, independent of command parsing."""

from __future__ import annotations

import re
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


# Init.Meta.Defs defines a narrower set than the Unicode alphabet.
# In particular λ is a token, ᶜ can be a postfix and ₀ can only follow a name.
_LETTER = re.compile(
    r"[A-Za-z_\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
    r"\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03fb"
    r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f]"
)
_REST = re.compile(r"[0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]")


def identifier_start(c: str) -> bool:
    return c == "«" or _LETTER.fullmatch(c) is not None


def identifier_continue(c: str) -> bool:
    return _LETTER.fullmatch(c) is not None or _REST.fullmatch(c) is not None
