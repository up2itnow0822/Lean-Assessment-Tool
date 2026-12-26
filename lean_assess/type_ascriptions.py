"""Find complete Lean type annotations without resolving names or proof roles."""

from __future__ import annotations

from collections.abc import Iterator

from .local_terms import PROOF_VALUES
from .model import CLOSE, Token
from .syntax import BINDER_PREFIXES, FUN_ARROWS, LOCAL_BINDINGS, QUANTIFIERS
from .type_terms import matching_pairs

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


def standalone(tokens: list[Token], pairs: dict[int, int], first: int, end: int) -> bool:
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


def ascription(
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
        if domain := ascription(rhs, pairs, i, end, whole=True):
            return domain
        i, end = i + 1, end - 1
    return []


def shown_domain(terms: list[Token]) -> list[Token]:
    """Take the written type only if the show expression supplies the whole result."""
    if not terms or terms[0].value != "show":
        return []
    pairs = matching_pairs(terms)
    separator = show_separator(terms, 0, pairs)
    if separator is None or not standalone(terms, pairs, separator + 1, len(terms)):
        return []
    return terms[1:separator]
