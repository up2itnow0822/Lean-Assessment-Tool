"""Find the outer operator of a bounded, flat chain without invoking any Lean parsers."""

from __future__ import annotations

from collections.abc import Sequence
from typing import NamedTuple

from .model import Token
from .syntax import FUN_ARROWS
from .type_terms import group_indices, matching_pairs, ungroup

LIST_RELATIONS = {"<+:", "<:+", "<:+:"}
RELATIONS = LIST_RELATIONS | {
    "<=",
    ">=",
    "=",
    "≠",
    "≤",
    "≥",
    "<",
    ">",
    "∈",
    "∉",
    "⊆",
    "∧",
    "∨",
    "↔",
    "∣",
    "∼",
    "≃ₚ",
    "≍",
}


def relations_in(tail: list[str]) -> set[str]:
    """Boolean comparisons can coerce to proofs outside a function body."""
    relations = RELATIONS.intersection(tail)
    if FUN_ARROWS.isdisjoint(tail):
        relations.update({"==", "!=", "&&", "||"}.intersection(tail))
    return relations


# Init.Notation and Lean.Elab.Mixfix. An unannotated term parser starts
# at zero. Writing the named precedence min explicitly requests ten.
LEVELS = {"min": 10, "min1": 11, "lead": 1022, "arg": 1023, "max": 1024}
MAX_CHAIN = 64


class Binding(NamedTuple):
    precedence: int
    left: int | None
    right: int | None


class Product(NamedTuple):
    """Only evaluate product arguments when this operator is the outer result."""

    spans: tuple[tuple[int, int | None], ...] = ()

    def arguments(self, tokens: list[Token]) -> list[list[Token]]:
        return [
            [t for t in tokens if t.start >= start and (end is None or t.start < end)]
            for start, end in self.spans
        ]

    @staticmethod
    def direct(tokens: list[Token]) -> list[list[Token]]:
        pairs = matching_pairs(tokens)
        start = 2 if tokens[0].value == "@" else 1
        return [
            tokens[i : pairs.get(i, i) + 1]
            for i in group_indices(tokens, pairs, start, len(tokens))
        ]


class Operator(NamedTuple):
    symbol: tuple[str, ...]
    binding: Binding | None
    predicate: bool | Product


class Covered(NamedTuple):
    """Span between the first and last fixed parts of a structured notation."""

    start: int
    end: int
    operator: Operator


def level(spec: list[Token]) -> int | None:
    """Read literal priorities only. Never evaluate a precedence extension."""
    term = ungroup(spec)
    if len(term) != 1:
        return None
    value = term[0].value
    if value.isascii() and len(value) <= 5 and value.isdigit():
        return int(value)
    return LEVELS.get(value)


def binding(
    kind: str, precedence: int | None, operands: list[int | None], left: bool, right: bool
) -> Binding | None:
    """None on a side means the notation has no operand on that side."""
    if precedence is None or None in operands:
        return None
    if kind == "notation":
        return Binding(precedence, operands[0] if left else None, operands[-1] if right else None)
    if kind == "prefix":
        return Binding(precedence, None, precedence)
    if kind == "postfix":
        return Binding(precedence, precedence, None)
    return Binding(precedence, precedence + (kind != "infixl"), precedence + (kind != "infixr"))


# These operators can occur outside a judgment or in one of its inputs.
# A local definition is considered first, including for symbols like "=".
RELATION = Binding(50, 51, 51)
BUILTIN = {
    **dict.fromkeys(LIST_RELATIONS, Binding(50, 50, 51)),
    "∈": Binding(50, 50, 50),
    "∉": Binding(50, 50, 50),
    "∧": Binding(35, 36, 35),
    "∨": Binding(30, 31, 30),
    "&&": Binding(35, 35, 36),
    "||": Binding(30, 30, 31),
    "↔": Binding(20, 21, 21),
}


# Init.Notation and Init.Control.Basic also declare multi-token operators.
# A comparison inside the spelling of >>= or <$> is not a separate relation.
COMPOSITE = (
    Operator(("×", "'"), Binding(35, 36, 35), Product()),
    Operator(("⊕", "'"), Binding(30, 31, 30), False),
    Operator(("×",), Binding(35, 36, 35), False),
    Operator(("⊕",), Binding(30, 31, 30), False),
    Operator((">", ">="), Binding(55, 55, 56), False),
    Operator(("=", "<", "<"), Binding(55, 56, 55), False),
    Operator((">=", ">"), Binding(55, 56, 55), False),
    Operator(("<=", "<"), Binding(55, 56, 55), False),
    Operator(("<", "$", ">"), Binding(100, 101, 100), False),
    Operator(("<", "&", ">"), Binding(100, 101, 100), False),
    Operator(("<|", ">"), Binding(20, 21, 20), False),
    Operator((">", ">"), Binding(60, 61, 60), False),
    Operator(("<", "*", ">"), Binding(60, 60, 61), False),
    Operator(("<", "*"), Binding(60, 60, 61), False),
    Operator(("*", ">"), Binding(60, 60, 61), False),
)


def spells(tokens: Sequence[Token], index: int, symbol: tuple[str, ...]) -> bool:
    """Whitespace separates tokens of two different operators."""
    if index + len(symbol) > len(tokens):
        return False
    for i, word in enumerate(symbol, index):
        if tokens[i].value != word or (i > index and tokens[i - 1].end != tokens[i].start):
            return False
    return True


def _local(tokens: Sequence[Token], index: int, choices: list[Operator]) -> Operator | None:
    """Lean's lexer selects the longest declared atom before parsing."""
    result = None
    for option in choices:
        if not spells(tokens, index, option.symbol):
            continue
        if result is None or len(option.symbol) > len(result.symbol):
            result = option
        elif result.symbol == option.symbol and result != option:
            # Keeping a possible implementation is safer than treating it as proof.
            result = Operator(result.symbol, None, False)
    return result


def _operator(
    tokens: list[Token], index: int, choices: list[Operator], relations: set[str]
) -> tuple[Operator | None, bool]:
    current = tokens[index]
    if current.value == "." and index + 1 < len(tokens):
        # Anonymous constructors and projections are not isolated infix dots.
        field = tokens[index + 1]
        if current.end == field.start and field.kind in {"ident", "number"}:
            return None, False
    local = _local(tokens, index, choices)
    for builtin in COMPOSITE:
        if local and len(local.symbol) >= len(builtin.symbol):
            continue
        if spells(tokens, index, builtin.symbol):
            return builtin, current.value in {"×", "⊕"}
    word = tokens[index].value
    if not local and word in relations:
        return Operator((word,), BUILTIN.get(word, RELATION), True), False
    return local, local is not None


# The content of an ordinary operand is irrelevant to the outer operator.
# Its original tokens are retained by every other phase of the assessment.
ATOM = Operator((), Binding(LEVELS["max"], None, None), False)


# Lean.Parser.Term.app accepts a function at max followed by one or more
# arguments at arg. Only the first argument starts a new application.
APPLICATION = Operator((), Binding(LEVELS["lead"], LEVELS["max"], LEVELS["arg"]), False)


def _append(chain: list[Operator], term: Operator) -> None:
    if chain:
        previous = chain[-1]
        if previous is ATOM and term is ATOM:
            return
        before, after = previous.binding, term.binding
        if before and before.right is None and after and after.left is None:
            chain.append(APPLICATION)
    chain.append(term)


def _follows(root: Operator | None, op: Operator, limit: Binding) -> bool:
    if root is None:
        return limit.left is None
    if root is APPLICATION and op is APPLICATION:
        return True
    previous = root.binding
    return limit.left is not None and previous is not None and previous.precedence >= limit.left


def _outer(chain: list[Operator], start: int, minimum: int) -> tuple[int, Operator | None]:
    """Return the first unused term and the root. Each call consumes at least one item."""
    root = None
    i = start
    while i < len(chain):
        op = chain[i]
        limit = op.binding
        if limit is None or limit.precedence < minimum:
            break
        if not _follows(root, op, limit):
            break
        i += 1
        if limit.right is not None:
            i, operand = _outer(chain, i, limit.right)
            if operand is None:
                return i, None
        root = op
    return i, root


def _locate(op: Operator, tokens: list[Token], i: int) -> Operator:
    if not isinstance(op.predicate, Product):
        return op
    last = tokens[i + len(op.symbol) - 1]
    return op._replace(predicate=Product(((0, tokens[i].start), (last.end, None))))


def _after(tokens: list[Token], i: int, end: int) -> int:
    while i < len(tokens) and tokens[i].start < end:
        i += 1
    return i


def classify_chain(
    tokens: list[Token], choices: list[Operator], relations: set[str], covered: dict[int, Covered]
) -> bool | Product | None:
    """Grouped operands are single tokens. Resolve the result before looking inside."""
    chain: list[Operator] = []
    custom = False
    count = i = 0
    while i < len(tokens):
        if region := covered.get(tokens[i].start):
            op = region.operator
            custom = True
            i = _after(tokens, i, region.end)
        else:
            op, local = _operator(tokens, i, choices, relations)
            custom |= local
            if op is not None:
                op = _locate(op, tokens, i)
            i += len(op.symbol) if op else 1
        if op is not None:
            count += 1
            if count > MAX_CHAIN:
                return False
        _append(chain, op or ATOM)
    if not custom:
        return None
    return _result(chain, relations)


def _result(chain: list[Operator], relations: set[str]) -> bool | Product | None:
    end, result = _outer(chain, 0, 0)
    if end != len(chain) or result is None:
        return False
    # Pass ordinary applications back for lookup by function name.
    if result is APPLICATION and not relations:
        return None
    return result.predicate
