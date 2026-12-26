"""Match fixed notation fragments without evaluating Lean syntax extensions."""

from __future__ import annotations

from typing import NamedTuple

from .lexer import CLOSE, OPEN
from .model import Token
from .precedence import LEVELS, MAX_CHAIN, Covered, Operator, Product, spells
from .syntax import EXISTENTIALS, Command
from .type_terms import group_indices, matching_pairs

PUNCTUATION = set(OPEN) | set(CLOSE) | {",", ";"}
MAX_FORMS = 8
Pattern = tuple[str | None, ...]


class Form(NamedTuple):
    pattern: Pattern
    operator: Operator
    joints: frozenset[int]

    def marker(self) -> str:
        if self.pattern[:4] == (None, "[", None, "]") and len(self.pattern) > 4:
            return self.pattern[4] or ""
        fixed = next((p for p in self.pattern if p is not None), "")
        if fixed == ";" and len(self.operator.symbol) > 1:
            return fixed
        return "" if fixed in PUNCTUATION else fixed


def product_override(forms: list[Form], marker: str) -> bool:
    """× and ×' share a leading token. An override of one leaves the other intact."""
    if len(forms) > MAX_FORMS:
        return True
    primed = marker == "×'"
    return any((form.operator.symbol == ("×", "'")) == primed for form in forms)


def literal_marker(t: Token) -> str:
    if t.value.startswith('literal:"') and t.value.endswith('"'):
        return t.value.removeprefix('literal:"')[:-1].strip()
    return ""


def _parser_start(rest: list[Token], pairs: dict[int, int]) -> int:
    """Skip precedence, name and priority in a syntax declaration."""
    i = 0
    if rest and rest[0].value == ":":
        i = pairs.get(1, 1) + 1
    for label in ("name", "priority"):
        if i in pairs and [t.value for t in rest[i : i + 3]] == ["(", label, ":="]:
            i = pairs[i] + 1
    return i


def _term_parser(rest: list[Token], pairs: dict[int, int], start: int) -> bool:
    stop = next(
        (j for j in group_indices(rest, pairs, start, len(rest)) if rest[j].value in {"=>", "<="}),
        len(rest),
    )
    return stop >= 2 and [t.value for t in rest[stop - 2 : stop]] == [":", "term"]


def _syntax_head(cmd: Command, rest: list[Token]) -> str:
    """Only a leading token in term syntax can change a literal receiver."""
    pairs = matching_pairs(rest)
    i = _parser_start(rest, pairs)
    if (
        cmd.kind in {"macro", "elab"}
        and i + 1 < len(rest)
        and rest[i].kind == "ident"
        and rest[i + 1].value == ":"
    ):
        i += 2
    if cmd.kind != "notation":
        if not _term_parser(rest, pairs, i):
            return ""
        while i in pairs and rest[i].value == "(":
            i += 1
    return literal_marker(rest[i]) if i < len(rest) else ""


def collection_syntax(cmd: Command) -> Form | None:
    """Record a literal opener without trying to evaluate the expansion.

    A whole delimiter pair is a visibility key. The lexer emits each bracket
    separately, so this entry cannot act as a term or operator in an expression.
    An operand before the bracket, as in `xs "[" i "]"`, rules out a literal.
    """
    symbol = _syntax_head(cmd, cmd.rest)
    if symbol not in {"[", "[]", "#[", "#[]", "#v[", "#v[]"}:
        return None
    key = symbol.partition("[")[0] + "[]"
    return Form((key,), Operator((key,), None, False), frozenset())


def _slot_end(tokens: list[Token], pairs: dict[int, int], index: int, stop: str | None) -> int:
    while index < len(tokens) and tokens[index].value != stop:
        index = pairs.get(index, index) + 1
    return index


def _operand_end(
    tokens: list[Token], pairs: dict[int, int], start: int, pattern: Pattern, position: int
) -> int:
    if position + 1 == len(pattern):
        return len(tokens)
    stop = pattern[position + 1]
    if position == 1 and pattern[0] in EXISTENTIALS and stop != ",":
        # A required keyword in the body cannot match across a binder comma.
        comma = _slot_end(tokens, pairs, start, ",")
        end = _slot_end(tokens, pairs, start, stop)
        return start if comma < end else end
    return _slot_end(tokens, pairs, start, stop)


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
            i = _operand_end(tokens, pairs, i, pattern, j)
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


def atomic_argument(form: Form, tokens: list[Token]) -> bool:
    """Does one tight literal or prefix application cover the entire value?"""
    binding = form.operator.binding
    if binding is None or binding.left is not None or binding.precedence < LEVELS["arg"]:
        return False
    pairs = matching_pairs(tokens)
    span = _match(form, tokens, pairs, 0)
    if span is None:
        return False
    if binding.right is None:
        return span.end == tokens[-1].end
    first = len(form.pattern) - 1
    return bool(form.operator.symbol) and pairs.get(first, first) == len(tokens) - 1


def _typed_binders(tokens: list[Token]) -> set[int]:
    """Index bare typed binders in one reverse pass, including shared domains."""
    typed: set[int] = set()
    end = len(tokens)
    for i in reversed(range(len(tokens))):
        token = tokens[i]
        if token.value in EXISTENTIALS and i + 1 < end < len(tokens) and tokens[end].value == ":":
            typed.add(i)
        if token.kind != "ident" or token.value in {"fun", "let"}:
            end = i
    return typed


def _starts(form: Form, tokens: list[Token], i: int) -> bool:
    """All pieces of a quoted atom must touch in the submitted source."""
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


def _leading_match(
    form: Form, tokens: list[Token], pairs: dict[int, int], index: int, typed: set[int]
) -> bool:
    """An infix occurrence or a shared first token does not own an existential."""
    if form.pattern[0] != tokens[index].value or not _starts(form, tokens, index):
        return False
    if form.pattern[1:2] == (None,) and index in typed and form.pattern[2:3] != (":",):
        return False
    return _match(form, tokens, pairs, index) is not None


def binder_operators(tokens: list[Token], forms: dict[str, list[Form]]) -> frozenset[int] | None:
    """Use a full, bounded pattern match before changing any binder boundaries."""
    pairs = matching_pairs(tokens)
    typed = _typed_binders(tokens)
    result: set[int] = set()
    attempts = 0
    for i, token in enumerate(tokens):
        if not (visible := forms.get(token.value)):
            continue
        attempts += 1
        if attempts > MAX_CHAIN or len(visible) > MAX_FORMS:
            return None
        if any(_leading_match(form, tokens, pairs, i, typed) for form in visible):
            result.add(token.start)
    return frozenset(result)


def _combine(
    item: Covered, form: Form, covered: dict[int, Covered], patterns: dict[int, Pattern]
) -> bool:
    """Two parses must agree on the operator and the operand boundaries.

    A transition may have a longer version with one explicit label. In
    that case prefer the labeled spelling when both carry the same sort.
    """
    previous = covered.get(item.start)
    if previous and previous != item:
        if previous.operator != item.operator:
            return False
        old, new = patterns[item.start], form.pattern
        short, long = sorted((old, new), key=len)
        if short not in ((None, "[", None, "]", "⭢", None), (None, "[", None, "]", "↠", None)):
            return False
        if len(long) != 7 or long[:5] != short[:5] or long[-1] is not None:
            return False
        if previous.end > item.end:
            return True
    covered[item.start] = item
    patterns[item.start] = form.pattern
    return True


def covered_operators(
    forms: list[Form], tokens: list[Token], pairs: dict[int, int], top: list[int]
) -> dict[int, Covered] | None:
    """Match delimited operators per occurrence. Keep the trailing operand in the chain."""
    covered: dict[int, Covered] = {}
    patterns: dict[int, Pattern] = {}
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
            item = _match(form, tokens, pairs, index)
            if item and not _combine(item, form, covered, patterns):
                return None
    return covered
