"""Inspect declaration headers without interpreting user-defined term syntax."""

from __future__ import annotations

from collections.abc import Iterator

from .model import CLOSE, OPEN, Token

LOCAL_BINDINGS = {"let", "have", "letI", "haveI"}


def signature_tokens(tokens: list[Token], start: int) -> Iterator[tuple[int, str]]:
    """Skip assignments in type-level bindings and bars in a result match."""
    bindings = 0
    matching = False
    for i in outer_indices(tokens, start):
        word = tokens[i].value
        if word in LOCAL_BINDINGS:
            bindings += 1
        elif bindings and word in {":=", "←", "<-"}:
            bindings -= 1
        elif word == "match":
            matching = True
        elif word != "|" or not matching:
            yield i, word


def outer_indices(tokens: list[Token], start: int = 0) -> Iterator[int]:
    depth = 0
    for i in range(start, len(tokens)):
        value = tokens[i].value
        if value in CLOSE:
            depth = max(depth - 1, 0)
        if not depth:
            yield i
        if value in OPEN:
            depth += 1


def has_signature(tokens: list[Token], i: int) -> bool:
    # Bound lookahead through grouped binders, even in unfinished input.
    if i + 1 >= len(tokens) or tokens[i + 1].kind != "ident":
        return False
    header = tokens[i + 2 : i + 258]
    for j in outer_indices(header):
        v = header[j].value
        if v in {":", ":="}:
            return True
        if v not in OPEN and v not in CLOSE:
            return False
    return False


def unification_hint(tokens: list[Token], i: int) -> bool:
    """Require the bracketed header, where clause and constraint turnstile."""
    head = tokens[i + 1 : i + 257]
    if not head:
        return False
    start = int(head[0].kind == "ident" and head[0].value != "where")
    for j in outer_indices(head, start):
        word = head[j].value
        if word == "where":
            tail = [t.value for t in head[j + 1 :]]
            return "⊢" in tail or any(
                a == "|" and b == "-" for a, b in zip(tail, tail[1:], strict=False)
            )
        if word not in OPEN and word not in CLOSE:
            break
    return False
