"""Project embedded proof terms, retaining tactic blocks with data goals."""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass, field

from .lexer import CLOSE, OPEN
from .model import Program, Semantic, Span, Token, contains, merge_spans
from .prop_types import DATA, PropNames, codomain, matching_pairs, proof_value, prop_binders
from .syntax import outer_indices

HINTS = {"decreasing_by", "termination_by", "termination_by?", "monotonicity_by"}


def _end(tokens: list[Token], i: int, *, local: bool = False) -> int:
    """Exclusive token boundary of an indented term or local hypothesis."""
    base = tokens[i]
    depth = 0
    indent = base.column
    if not local and i + 1 < len(tokens) and tokens[i + 1].line > base.line:
        indent = tokens[i + 1].column - 1
    for j in range(i + 1, len(tokens)):
        t = tokens[j]
        if not depth:
            if t.value in CLOSE or t.value == "," or (local and t.value == ";"):
                return j
            if t.line > base.line and t.column <= indent:
                return j
        depth += int(t.value in OPEN) - int(t.value in CLOSE)
    return len(tokens)


def _semantic_terms(sem: Semantic, tokens: list[Token]) -> list[Span]:
    first, end = tokens[0].start, tokens[-1].end
    a = bisect_right(sem.terms, first, key=lambda span: span[1])
    b = bisect_left(sem.terms, end, key=lambda span: span[0])
    return [(s, e) for s, e in sem.terms[a:b] if first <= s and e <= end]


def _hint_end(tokens: list[Token], i: int) -> int:
    for j in range(i + 1, len(tokens)):
        if tokens[j].line > tokens[i].line and tokens[j].column <= tokens[i].column:
            return j
        if tokens[j].value in CLOSE and tokens[j].line == tokens[i].line:
            return _end(tokens, i)
    return len(tokens)


def _annotated_data(values: list[Token]) -> bool:
    for i, t in enumerate(values[:32]):
        if t.value == ":" and i + 1 < len(values) and values[i + 1].value in DATA:
            return True
        if t.kind in {"number", "literal"}:
            return True
    return False


@dataclass
class Nested:
    program: Program
    tokens: list[Token]
    body: int
    props: PropNames
    spans: list[Span] = field(default_factory=list)
    data: set[int] = field(default_factory=set)

    def __post_init__(self):
        self.pairs = matching_pairs(self.tokens)
        self.native = _semantic_terms(self.program.semantic, self.tokens)
        self.spans.extend(self.native)
        self.binders = prop_binders(self.tokens[: self.body])

    def hide(self, a: int, b: int) -> None:
        if a < b:
            self.spans.append((self.tokens[a].start, self.tokens[b - 1].end))

    def defaults(self) -> None:
        """Check binder defaults except when they explicitly supply proof terms."""
        header = self.tokens[: self.body]
        start = None
        for i in outer_indices(header):
            if header[i].value == "(":
                start = i + 1
            elif start is not None and header[i].value == ")":
                self._default(start, i)
                start = None

    def _default(self, a: int, b: int) -> None:
        group = self.tokens[a:b]
        delimiters = {
            group[i].value: i for i in outer_indices(group) if group[i].value in {":", ":="}
        }
        colon, assign = delimiters.get(":"), delimiters.get(":=")
        if colon is None or assign is None or colon >= assign:
            return
        if self.props.proposition(group[colon + 1 : assign], self.binders):
            self.hide(a + assign + 1, b)
        else:
            self.data.add(a + assign + 1)

    def _argument_end(self, index: int) -> int:
        if index >= len(self.tokens):
            return len(self.tokens)
        if self.tokens[index].value == "by":
            return _end(self.tokens, index)
        return self.pairs.get(index, index) + 1

    def _explicit_constructor(self, i: int) -> None:
        second = self._argument_end(i)
        if i >= len(self.tokens) or second >= len(self.tokens):
            return
        value = i
        while value < second and self.tokens[value].value == "(":
            value += 1
        self.data.add(value)
        if self.tokens[second].value not in CLOSE and self.tokens[second].value not in {",", ";"}:
            self.hide(second, self._argument_end(second))

    def _proof_arguments(self) -> None:
        for i, t in enumerate(self.tokens):
            if t.value in {"Fin.mk", "Subtype.mk"}:
                self._explicit_constructor(i + 1)
            elif t.value == "'" and i and self.tokens[i - 1].value == "]":
                self.hide(i + 1, self._argument_end(i + 1))

    def constructor(self, typ: list[Token]) -> None:
        tail = codomain(typ)
        if not tail:
            return
        if "×" in tail or tail[0] == "Prod":
            self._pair()
        elif (
            tail[0] in {"Fin", "Subtype"}
            or typ[0].value == "{"
            and any(t.value == "∕" or t.value == "/" for t in typ)
        ):
            self._subtype()

    def _pair(self) -> None:
        if self.body >= len(self.tokens) or self.tokens[self.body].value != "(":
            return
        for i in outer_indices(self.tokens, self.body + 1):
            if self.tokens[i].value == ")":
                break
            if self.tokens[i].value == ",":
                self.data.update({self.body + 1, i + 1})

    def _constructor_start(self) -> tuple[int, bool]:
        t = self.tokens
        first = self.body
        if first < len(t) and t[first].value == "by":
            first += 1
        refine = first < len(t) and t[first].value == "refine"
        if first < len(t) and t[first].value in {"refine", "exact"}:
            first += 1
        return first, refine

    def _subtype(self) -> None:
        """In a Fin or Subtype constructor only the second field is a proof."""
        t = self.tokens
        first, refine = self._constructor_start()
        if first + 1 < len(t) and t[first].value == "." and t[first + 1].value == "mk":
            self._explicit_constructor(first + 2)
        if first not in self.pairs or t[first].value != "⟨":
            return
        end = self.pairs[first]
        for i in outer_indices(t, first + 1):
            if i >= end:
                return
            if t[i].value == ",":
                self._fields(first, i, end, refine)
                return

    def _fields(self, first: int, comma: int, end: int, refine: bool) -> None:
        self.data.add(first + 1)
        self.hide(comma + 1, end)
        if refine and not self.program.semantic.version:
            if any(t.value in {"?_", "_", "?", "·"} for t in self.tokens[first + 1 : comma]):
                return
            if any(t.value in {"?_", "_", "?"} for t in self.tokens[comma + 1 : end]):
                self.hide(end + 1, len(self.tokens))

    def _hypothesis(self, i: int) -> int:
        tokens = self.tokens
        # Bound header work even for adversarial, unfinished "let" chains.
        head = tokens[i + 1 : i + 97]
        positions = [j for j in outer_indices(head) if head[j].value == ":="]
        if not positions:
            return i + 1
        k = positions[0]
        if any(t.value in {"let", "have", ";"} for t in head[:k]):
            return i + 1
        assign = i + k + 1
        if (
            assign + 1 >= len(tokens)
            or tokens[assign + 1].start in self.program.semantic.data_tactics
        ):
            return i + 1
        if self._binding_is_proof(i, assign):
            end = _end(tokens, i, local=True)
            if end > assign:
                return end + int(end < len(tokens) and tokens[end].value == ";")
        self.data.add(assign + 1)
        return i + 1

    def _binding_is_proof(self, i: int, assign: int) -> bool:
        head = self.tokens[i + 1 : assign]
        rhs = self.tokens[assign + 1 : assign + 33]
        for j in outer_indices(head):
            if head[j].value == ":":
                return self.props.proposition(head[j + 1 :], self.binders)
        if proof_value(rhs) or contains(self.native, rhs[0].start):
            return True
        if self.tokens[i].value == "let" or rhs[0].value not in {"by", "sorry", "admit"}:
            return False
        if _annotated_data(rhs[: _end(rhs, 0)]):
            return False
        self.program.uncertain += 1
        return True

    def _suffices(self, i: int) -> None:
        # The immediate continuation has the *old* goal. The following tactic
        # discharges the new one. Lean gives exact ranges in trusted mode.
        t = self.tokens
        head = t[i + 1 : i + 96]
        j = next((k for k in outer_indices(head) if head[k].value == "by"), None)
        if j is None:
            return
        self.data.add(i + 1 + j)
        if self.program.semantic.version:
            return
        start = next((k + 1 for k in outer_indices(head[:j]) if head[k].value == ":"), 0)
        if self.props.proposition(head[start:j], self.binders):
            end = _end(t, i, local=True)
            self.hide(end, len(t))

    def _step(self, i: int) -> int:
        t = self.tokens[i]
        if t.value in HINTS:
            return _hint_end(self.tokens, i)
        if t.value in {"have", "let"}:
            return self._hypothesis(i)
        if t.value == "suffices":
            self._suffices(i)
        elif t.value == "by" and i != self.body and i not in self.data:
            if t.start in self.program.semantic.data_tactics or contains(self.native, t.start):
                return i + 1
            self.program.uncertain += 1
            return _end(self.tokens, i)
        return i + 1

    def regions(self, typ: list[Token]) -> list[Span]:
        self.defaults()
        self._proof_arguments()
        self.constructor(typ)
        initial = merge_spans(self.spans)
        i = 0
        while i < len(self.tokens):
            if contains(initial, self.tokens[i].start):
                i += 1
                continue
            j = self._step(i)
            if j > i + 1:
                self.hide(i, j)
            i = j
        return merge_spans(self.spans)
