"""Recognize a new term after a complete expression, including split operators."""

from __future__ import annotations

from .model import OPEN, Token

TRAILING = {"else", "then", "with", "from", "in", "catch", "finally", "matches"}
# The first lexical token of a leading term parser can be shorter
# than its notation. For example, the scanner emits three '~' tokens
# for '~~~'. Check against Std's Pratt tables in tools/TermSymbols.lean.
BEGIN_SYMBOLS = set(OPEN) | set("@!?¬∅⊤⊥·.~`‹↑↥⇑∀∃⋯←λΣ") | {"<-", "Σ'"}
# Distinguish list literals and ranges from remainder and multiplication,
# and explicit universe levels and equivalence from .field and <-.
JOINED = {("%", "["): True, ("*", ".."): True, (".", "{"): False, ("<-", ">"): False}


def starts_term(tokens: list[Token], i: int) -> bool:
    """A line starting with a trailing operator continues the expression."""
    t = tokens[i]
    if t.value in TRAILING:
        return False
    if i + 1 < len(tokens) and t.end == tokens[i + 1].start:
        role = JOINED.get((t.value, tokens[i + 1].value))
        if role is not None:
            return role
    return t.kind != "symbol" or t.value in BEGIN_SYMBOLS
