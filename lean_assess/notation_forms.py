"""Match fixed notation fragments without evaluating Lean syntax extensions."""

from __future__ import annotations

from typing import NamedTuple

from .lexer import CLOSE, OPEN
from .model import Token
from .precedence import MAX_CHAIN, Covered, Operator, Product, spells
from .syntax import EXISTENTIALS

PUNCTUATION = set(OPEN) | set(CLOSE) | {",", ";"}
Pattern = tuple[str | None, ...]


class Form(NamedTuple):
    pattern: Pattern
    operator: Operator
    joints: frozenset[int]

    def marker(self) -> str:
        fixed = next((p for p in self.pattern if p is not None), "")
        if fixed == ";" and len(self.operator.symbol) > 1:
            return fixed
        return "" if fixed in PUNCTUATION else fixed


def _slot_end(tokens: list[Token], pairs: dict[int, int], index: int, stop: str | None) -> int:
    while index < len(tokens) and tokens[index].value != stop:
        index = pairs.get(index, index) + 1
    return index


def _match(form: Form, tokens: list[Token], pairs: dict[int, int], start_at: int) -> Covered | None:
    """Keep interior operands inside the form, leaving both outer slots to the parser."""
    pattern = form.pattern
    spans = []
    fixed = []
    i = start_at
    for j, atom in enumerate(pattern):
        if i == len(tokens) or (j in form.joints and tokens[i - 1].end != tokens[i].start):
            return None
        if atom is None:
            start = i
            i = (
                len(tokens)
                if j + 1 == len(pattern)
                else _slot_end(tokens, pairs, i, pattern[j + 1])
            )
            if i == start:
                return None
            spans.append((tokens[start].start, tokens[i - 1].end))
        elif tokens[i].value == atom:
            fixed.append(tokens[i])
            i += 1
        else:
            return None
    if not fixed:
        return None
    op = form.operator
    if isinstance(op.predicate, Product):
        op = op._replace(predicate=Product(tuple(spans)))
    return Covered(fixed[0].start, fixed[-1].end, op)


def _binder_syntax(tokens: list[Token], start: int) -> bool:
    """A bare typed binder cannot fill the term slot in a comma notation."""
    i = start + 1
    while i < len(tokens) and tokens[i].kind == "ident" and tokens[i].value not in {"fun", "let"}:
        i += 1
    return start + 1 < i < len(tokens) and tokens[i].value == ":"


def _starts(form: Form, tokens: list[Token], i: int) -> bool:
    """All pieces of a quoted atom must touch in the submitted source."""
    if (
        form.pattern[0] in EXISTENTIALS
        and form.pattern[1:3] == (None, ",")
        and _binder_syntax(tokens, i)
    ):
        return False
    if form.operator.symbol:
        return spells(tokens, i, form.operator.symbol)
    pos = int(form.pattern[0] is None)
    if pos >= len(form.pattern) or form.pattern[pos] != tokens[i].value:
        return False
    n = 1
    while pos + n in form.joints:
        j = i + n
        if j >= len(tokens) or tokens[j].start != tokens[j - 1].end:
            return False
        if tokens[j].value != form.pattern[pos + n]:
            return False
        n += 1
    return True


def replaces_binder(tokens: list[Token], index: int, forms: list[Form]) -> bool:
    """Only a visible, correctly spelled notation can displace a built-in binder."""
    return any(_starts(form, tokens, index) for form in forms)


def covered_operators(
    forms: list[Form], tokens: list[Token], pairs: dict[int, int], top: list[int]
) -> dict[int, Covered] | None:
    """Match delimited operators per occurrence. Keep the trailing operand in the chain."""
    covered: dict[int, Covered] = {}
    remaining = MAX_CHAIN
    for form in forms:
        if form.operator.symbol:
            continue
        starts = [0] if form.pattern[0] is None else top
        for index in starts:
            if form.pattern[0] is not None and not _starts(form, tokens, index):
                continue
            remaining -= 1
            if remaining < 0:
                return None
            if item := _match(form, tokens, pairs, index):
                if item.start in covered:
                    return None
                covered[item.start] = item
    return covered
