"""Distinguish explicitly shown evidence from explicitly typed executable terms."""

from __future__ import annotations

from collections.abc import Iterator
from typing import Protocol

from .local_terms import PROOF_VALUES
from .model import CLOSE, Token
from .names import Exports
from .prop_types import PropNames
from .records import Projection
from .recursive_layout import RESULT_TAIL, Scope
from .syntax import BINDER_PREFIXES, FUN_ARROWS, LOCAL_BINDINGS, QUANTIFIERS
from .type_terms import group_span, matching_pairs, returned_binding, ungroup


class TermContext(Protocol):
    """Resolve a written domain using only the locals in scope at that term."""

    def context(self, domain: list[Token]) -> Exports: ...
    def role(self, i: int, domain: list[Token]) -> bool | None: ...


_PATTERN = {"match", "match?", "match_expr", "|"}
_HEADER = BINDER_PREFIXES | _PATTERN | {"if", "bif", "unless", "suffices", "obtain"}
_BODY = FUN_ARROWS | {";", ":=", "←", "<-", "then", "else", "with", "from"}


def _separators(tokens: list[Token], pairs: dict[int, int], first: int, end: int) -> Iterator[int]:
    """Yield outer separators only. Each binder owns its colon, and a
    pattern or discriminant list owns commas up to its body.
    """
    header = ""
    i = first
    while i < end:
        word = tokens[i].value
        if word in _HEADER:
            header = word
        elif word in _BODY:
            header = ""
        elif word == ",":
            if header in QUANTIFIERS:
                header = ""
            elif header not in _PATTERN:
                yield i
        # Bare patterns do not bind a colon. A pipe can also start a
        # tactic such as `first | exact ...` with no following arrow.
        elif word in {"▸", "|>"} or (
            word == ":" and header in {"", "|"} and not tokens[i].operator_part
        ):
            yield i
        i = pairs.get(i, i) + 1


def show_separator(tokens: list[Token], start: int, pairs: dict[int, int]) -> int | None:
    """Lean accepts a show term followed by either fromTerm or byTactic."""
    i, pending = start + 1, 0
    # Bound lookahead and skip balanced groups. An unfinished show must
    # never pick up a delimiter in the next argument or an outer expression.
    while i + 1 < len(tokens) and i - start <= 512:
        word = tokens[i].value
        if word in {"from", "by"}:
            return i if i > start + 1 else None
        if word in LOCAL_BINDINGS:
            pending += 1
        elif word == ";" and pending:
            pending -= 1
        elif word in CLOSE or word == "show" or (not pending and word in {";", ":="}):
            return None
        i = pairs.get(i, i) + 1
    return None


def _standalone(tokens: list[Token], pairs: dict[int, int], first: int, end: int) -> bool:
    """The rest of a tuple or an outer computation need not be a proof."""
    return first < end and all(
        tokens[i].value == ":" for i in _separators(tokens, pairs, first, end)
    )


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


def _result_colon(tokens: list[Token], pairs: dict[int, int], left: int, end: int) -> int | None:
    """Skip binder colons, including named tests and match discriminants.

    Once the value ends, all remaining branches and binders belong to the
    type. In particular, a second `if h : ...` cannot cancel that split.
    """
    for i in _separators(tokens, pairs, left + 1, end):
        if tokens[i].value == ",":
            return None
        if tokens[i].value == ":":
            return i if i > left + 1 else None
    return None


def _ascription(
    tokens: list[Token], pairs: dict[int, int], left: int, end: int, *, whole: bool = False
) -> list[Token]:
    """Recognize a complete (term : type), without treating a binder as an operand."""
    if not 4 <= end - left <= 512:
        return []
    split = _result_colon(tokens, pairs, left, end)
    if split is None:
        return []
    # A complete expression cannot be a binder, even if a lone name
    # and its type are enclosed in a second pair of parentheses.
    if not whole and _binder(tokens, left, split, end):
        return []
    return tokens[split + 1 : end]


def ascribed_domain(rhs: list[Token]) -> list[Token]:
    """Read an ascription only when it determines the complete result."""
    pairs = matching_pairs(rhs)
    i, end = 0, len(rhs) - 1
    while i < end and rhs[i].value == "(" and pairs.get(i) == end:
        if domain := _ascription(rhs, pairs, i, end, whole=True):
            return domain
        i, end = i + 1, end - 1
    return []


def shown_domain(terms: list[Token]) -> list[Token]:
    """Take the written type only if the show expression supplies the whole result."""
    if not terms or terms[0].value != "show":
        return []
    pairs = matching_pairs(terms)
    separator = show_separator(terms, 0, pairs)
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


def _exact_value(n: Projection, first: int, end: int) -> tuple[int, int]:
    """An exact step that closes the whole goal returns its operand."""
    while first + 2 < end and n.tokens[first].value == "by":
        i = first + 1
        if n.tokens[i].value == "{" and n.pairs.get(i) == end - 1:
            i, end = i + 1, end - 1
        if i >= end or n.tokens[i].value != "exact":
            break
        first, end = group_span(n.tokens, n.pairs, i + 1, end)
        n.argument(first, end, False)
    return first, end


def _data_term(n: Projection, first: int, end: int, returned: set[int]) -> None:
    """In `have x := value; x`, the value inherits the term's data type."""
    n.argument(first, end, False)
    if end - first > 512:
        return
    first, end = group_span(n.tokens, n.pairs, first, end)
    first, end = _exact_value(n, first, end)
    if first < end and n.tokens[first].value == "have" and returned_binding(n.tokens[first:end]):
        returned.add(first)


def _ascribed_results(n: Projection, types: TermContext, native: bool) -> set[int]:
    returned: set[int] = set()
    for left, end in n.pairs.items():
        if left < n.body or n.tokens[left].value != "(":
            continue
        if domain := _ascription(n.tokens, n.pairs, left, end):
            role = types.role(left, domain)
            if role is False:
                _data_term(n, left + 1, end - len(domain) - 1, returned)
            elif role and not native:
                n.hide(left, end + 1)
    return returned


def _shown_end(n: Projection, show: int, first: int) -> int:
    """An enclosing initializer bounds the term, even on a shared line.

    Its own separators still matter. In particular a leading parenthesis
    can open a tuple, with a comma before the matching close.
    """
    tokens = n.tokens
    limit = n.initializer_limits.get(show, len(tokens))
    scope = Scope(0)
    i = first
    while i < limit and i - first <= 512:
        if tokens[i].value in RESULT_TAIL or scope.ended(tokens[i], tokens[i - 1].value):
            break
        i = n.pairs.get(i, i) + 1
    return i


def explicit_results(n: Projection, types: TermContext, native: bool) -> set[int]:
    """Mark data tactics and proof operands while preserving adjacent program terms."""
    returned = _ascribed_results(n, types, native)
    t = n.tokens
    covered = n.body
    for i in range(n.body, len(t)):
        if i < covered or t[i].value != "show":
            continue
        if (separator := show_separator(t, i, n.pairs)) is None:
            continue
        role = types.role(i, t[i + 1 : separator])
        first = separator + int(t[separator].value == "from")
        if role is False:
            _data_term(n, first, _shown_end(n, i, first), returned)
        elif role and not native and i and t[i - 1].value == "(":
            close = n.pairs.get(i - 1)
            if close is not None and _standalone(t, n.pairs, first, close):
                covered = close + 1
                n.hide(i - 1, covered)
    return returned
