"""Distinguish explicitly shown evidence from explicitly typed executable terms."""

from __future__ import annotations

from typing import Protocol

from .model import CLOSE, Token
from .names import Exports
from .prop_types import PROOF_VALUES, PropNames
from .records import Projection
from .syntax import QUANTIFIERS
from .type_terms import matching_pairs, ungroup


class TermContext(Protocol):
    """Resolve a written domain using only the locals in scope at that term."""

    def context(self, domain: list[Token]) -> Exports: ...
    def role(self, i: int, domain: list[Token]) -> bool | None: ...


def _separator(tokens: list[Token], start: int, pairs: dict[int, int]) -> int | None:
    """Lean accepts a show term followed by either fromTerm or byTactic."""
    i = start + 1
    # Bound lookahead and skip balanced groups. An unfinished show must
    # never pick up a delimiter in the next argument or an outer expression.
    while i + 1 < len(tokens) and i - start <= 512:
        word = tokens[i].value
        if word in {"from", "by"}:
            return i if i > start + 1 else None
        if word in CLOSE or word in {"show", ";", ":="}:
            return None
        i = pairs.get(i, i) + 1
    return None


def _standalone(tokens: list[Token], pairs: dict[int, int], first: int, end: int) -> bool:
    """The rest of a tuple or an outer computation need not be a proof."""
    i = first
    while i < end:
        if tokens[i].value in {",", "|>", "▸"}:
            return False
        i = pairs.get(i, i) + 1
    return first < end


def _binder(tokens: list[Token], left: int, split: int, end: int) -> bool:
    """An application can look like binder names. Check the surrounding grammar."""
    if not left or tokens[left + 1].value in PROOF_VALUES | {"by", "sorry", "admit"}:
        return False
    if not all(t.kind == "ident" for t in tokens[left + 1 : split]):
        return False
    # A lone name can be a field or parameter, including immediately after
    # := in older class declarations. Only applications need disambiguation.
    if split == left + 2:
        return True
    if end + 1 < len(tokens) and tokens[end + 1].value in {
        "→",
        "->",
        "×",
        "×'",
        ":",
        ":=",
        "=>",
        "↦",
    }:
        return True
    for j in range(left - 1, max(-1, left - 97), -1):
        word = tokens[j].value
        if word in {
            "let",
            "have",
            "fun",
            "λ",
            "∀",
            "forall",
            "∃",
            "exists",
            "Σ",
            "Σ'",
            "|",
            "where",
        }:
            return True
        if word in {":=", ";", "=>", "↦", "from", "return", "exact", ",", "by", "←", "<-"}:
            return False
    return False


def _after_binders(tokens: list[Token], pairs: dict[int, int], i: int, end: int) -> int:
    """Skip the domain colon and comma of one quantified type."""
    i += 1
    while i < end:
        if tokens[i].value == ",":
            return i + 1
        if tokens[i].value in {";", ":=", "=>", "↦", "←", "|"}:
            break
        i = pairs.get(i, i) + 1
    return end + 1


def _result_colon(tokens: list[Token], pairs: dict[int, int], left: int, end: int) -> int | None:
    """Locate the outer colon that survives all branch and binding separators."""
    split = None
    i = left + 1
    while i < end:
        word = tokens[i].value
        if split is not None and word in QUANTIFIERS:
            i = _after_binders(tokens, pairs, i, end)
            continue
        if word == ":":
            if split is not None or i == left + 1:
                return None
            split = i
        elif word in {",", "▸"}:
            return None
        elif word in {";", ":=", "=>", "↦", "←", "<-", "|", "then", "else", "with"}:
            # A preceding colon belongs to the condition, binder or local
            # declaration. A trailing colon can still ascribe the whole term.
            split = None
        i = pairs.get(i, i) + 1
    return split if i == end else None


def _ascription(tokens: list[Token], pairs: dict[int, int], left: int, end: int) -> list[Token]:
    """Recognize a complete (term : type), without treating a binder as an operand."""
    if not 4 <= end - left <= 512:
        return []
    split = _result_colon(tokens, pairs, left, end)
    if split is None:
        return []
    if _binder(tokens, left, split, end):
        return []
    return tokens[split + 1 : end]


def ascribed_domain(rhs: list[Token]) -> list[Token]:
    """Read an ascription only when it determines the complete result."""
    pairs = matching_pairs(rhs)
    i, end = 0, len(rhs) - 1
    while i < end and rhs[i].value == "(" and pairs.get(i) == end:
        if domain := _ascription(rhs, pairs, i, end):
            return domain
        i, end = i + 1, end - 1
    return []


def shown_domain(terms: list[Token]) -> list[Token]:
    """Take the written type only if the show expression supplies the whole result."""
    if not terms or terms[0].value != "show":
        return []
    pairs = matching_pairs(terms)
    separator = _separator(terms, 0, pairs)
    if separator is None or not _standalone(terms, pairs, separator + 1, len(terms)):
        return []
    return terms[1:separator]


def shown_proof(
    rhs: list[Token], scope: PropNames, binders: Exports, types: TermContext | None = None
) -> bool:
    """Only treat a whole initializer as evidence when its entire result is shown."""
    if types is None and rhs and rhs[0].value == "(" and (domain := ascribed_domain(rhs)):
        return scope.proposition(domain, binders)
    if not any(t.value == "show" for t in rhs[:32]):
        return False
    domain = shown_domain(ungroup(rhs))
    return bool(domain) and scope.proposition(domain, types.context(domain) if types else binders)


def _ascribed_results(n: Projection, types: TermContext, native: bool) -> None:
    for left, end in n.pairs.items():
        if left < n.body or n.tokens[left].value != "(":
            continue
        if domain := _ascription(n.tokens, n.pairs, left, end):
            role = types.role(left, domain)
            if role is False:
                n.argument(left + 1, end, False)
            elif role and not native:
                n.hide(left, end + 1)


def explicit_results(n: Projection, types: TermContext, native: bool) -> None:
    """Mark data tactics and proof operands while preserving adjacent program terms."""
    _ascribed_results(n, types, native)
    t = n.tokens
    covered = n.body
    for i in range(n.body, len(t)):
        if i < covered or t[i].value != "show":
            continue
        if (separator := _separator(t, i, n.pairs)) is None:
            continue
        role = types.role(i, t[i + 1 : separator])
        first = separator + int(t[separator].value == "from")
        if role is False:
            n.argument(first, len(t), False)
        elif role and not native and i and t[i - 1].value == "(":
            close = n.pairs.get(i - 1)
            if close is not None and _standalone(t, n.pairs, first, close):
                covered = close + 1
                n.hide(i - 1, covered)
