"""Project embedded proof terms, retaining tactic blocks with data goals."""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from copy import copy
from dataclasses import dataclass, field

from .applications import Signature
from .arguments import Arguments, lambda_value
from .callbacks import Callbacks, DefaultScope
from .delayed import Delayed
from .domain_names import default_values
from .free_names import Captures
from .lexer import CLOSE, OPEN
from .local_scopes import LocalScopes
from .model import Program, Semantic, Span, Token, contains, merge_spans
from .names import Exports, Record
from .pair_fields import result_pair
from .prop_types import PropNames, proof_head, proof_value
from .recursion import RecursiveGroups
from .references import record_operations
from .resolution import DATA
from .result_bodies import ResultBodies
from .show_terms import explicit_results, shown_proof
from .syntax import LOCAL_BINDINGS, outer_indices
from .term_opens import TermOpens
from .type_terms import codomain, matching_pairs, value_range

HTML_DATA = DATA | {"Html", "Lean.Html"}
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


def _within(spans: list[Span], tokens: list[Token]) -> list[Span]:
    first, end = tokens[0].start, tokens[-1].end
    a = bisect_right(spans, first, key=lambda span: span[1])
    b = bisect_left(spans, end, key=lambda span: span[0])
    return [(s, e) for s, e in spans[a:b] if first <= s and e <= end]


def _hint_end(tokens: list[Token], i: int) -> int:
    for j in range(i + 1, len(tokens)):
        if tokens[j].line > tokens[i].line and tokens[j].column <= tokens[i].column:
            return j
        if tokens[j].value in CLOSE and tokens[j].line == tokens[i].line:
            return _end(tokens, i)
    return len(tokens)


def _binding_separator(tokens: list[Token], i: int) -> int | None:
    # Bound header work even for adversarial, unfinished "let" chains.
    head = tokens[i + 1 : i + 97]
    # Local recursion can give equations directly after a return type.
    stops = {":=", "|"} if head and head[0].value == "rec" else {":="}
    k = next((j for j in outer_indices(head) if head[j].value in stops), None)
    if k is None or any(t.value in {"let", "have", ";"} for t in head[:k]):
        return None
    return i + k + 1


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
    implementation: PropNames
    binders: Exports = field(default_factory=dict)
    spans: list[Span] = field(default_factory=list)
    data: set[int] = field(default_factory=set)
    parameters_start: int = 0
    inherited: dict[str, Signature] | None = None
    deferred: bool = False

    def __post_init__(self):
        # autoParam stores tactic syntax until a call supplies the goal.
        # Only the parameter role is known at the declaration. Use local
        # argument analysis for the syntax inside the stored default.
        self.semantic = Semantic() if self.deferred else self.program.semantic
        self.pairs = matching_pairs(self.tokens)
        self.expression_scopes: dict[int, PropNames] = {}
        self.open_labels: set[int] = set()
        self.open_terms: set[int] = set()
        TermOpens(self).index()
        self.permutations: list[list[tuple[int, int]]] = []
        self.recursive: set[int] = set()
        self.captured: set[str] = set()
        self.native = _within(self.semantic.terms, self.tokens)
        self.spans.extend(self.native)

    def scope_at(self, index: int) -> PropNames:
        outer = self.props if index < self.body else self.implementation
        return self.expression_scopes.get(index, outer)

    def hide(self, a: int, b: int) -> None:
        if a < b:
            self.spans.append((self.tokens[a].start, self.tokens[b - 1].end))

    def defaults(self) -> None:
        """Review each default as a term in the scope of earlier parameters."""
        scope = DefaultScope(self.props)
        self.default_ends: dict[int, int] = {}
        for binder, first, end, typ, earlier in default_values(
            self.tokens[: self.body], self.parameters_start
        ):
            scope.extend(earlier)
            self.default_ends[first] = end
            native = self.semantic.proof_defaults.get(binder)
            if native or (native is None and typ and self.props.proposition(typ, scope.local)):
                self.hide(first, end)
                continue
            if native is None and not typ and self.tokens[first].value == "by":
                # Lean stores an autoParam tactic for later elaboration. A missing
                # type gives source review no evidence that the goal is data.
                self.program.uncertain += 1
                self.hide(first, end)
                continue
            # Only the assignment precedes this expression. Its header has
            # no binders, so projecting it cannot recursively add defaults.
            sub = Nested(
                self.program,
                self.tokens[first - 1 : end],
                1,
                self.props,
                self.props,
                scope.local,
                inherited=scope.callbacks,
                deferred=self.tokens[first].value == "by",
            )
            self.spans.extend(sub.regions(typ, Record()))

    def argument(self, first: int, end: int, proof: bool) -> None:
        if first >= end:
            return
        if proof:
            self.hide(first, end)
            return
        while first < end and self.tokens[first].value == "(":
            first += 1
        if first < end:
            self.data.add(first)

    def reorder(self, fields: list[tuple[int, int]]) -> None:
        """Named arguments produce holes in binder order, not spelling order."""
        if any(a < 0 or b <= a or b > len(self.tokens) for a, b in fields):
            return
        if any(fields[i][0] < fields[i - 1][0] for i in range(1, len(fields))):
            self.permutations.append(fields)

    def _pair(self) -> None:
        if self.body >= len(self.tokens) or self.tokens[self.body].value != "(":
            return
        end = self.pairs.get(self.body, len(self.tokens))
        first = self.body + 1
        for i in outer_indices(self.tokens, first):
            if i >= end:
                break
            if self.tokens[i].value == ",":
                self.argument(first, i, False)
                first = i + 1
        if first > self.body + 1:
            self.argument(first, end, False)

    def _hypothesis(self, i: int, bindings: RecursiveGroups) -> int:
        tokens = self.tokens
        assign = _binding_separator(tokens, i)
        if (
            assign is None
            or assign + 1 >= len(tokens)
            or tokens[assign + 1].start in self.semantic.data_tactics
        ):
            return i + 1
        if self._binding_is_proof(i, assign):
            end = self._proof_end(i, assign + 1)
            if end > assign:
                bindings.local_proof(
                    i, assign, end, inferred=contains(self.initial, tokens[assign + 1].start)
                )
                return end + int(end < len(tokens) and tokens[end].value == ";")
        if tokens[assign].value == ":=":
            self.argument(assign + 1, len(tokens), False)
            if tokens[assign + 1].value in {"fun", "λ", "("}:
                head = tokens[i + 1 : assign]
                result = next(
                    (codomain(head[j + 1 :]) for j in outer_indices(head) if head[j].value == ":"),
                    [],
                )
                lambda_value(self, assign + 1, bool(result and result[0] in DATA))
        return i + 1

    def _proof_end(self, start: int, rhs: int) -> int:
        # An unbraced tactic block owns its semicolons. With a grouped,
        # braced or plain term a semicolon can resume the enclosing program.
        t = self.tokens
        if t[rhs].value in {"fun", "λ", "match", "if", "let", "have"}:
            end = LocalScopes(self).body_end(start, rhs - 1)
            if end is not None:
                return end
        if t[rhs].value == "by" and rhs + 1 < len(t) and t[rhs + 1].value != "{":
            return _end(t, rhs)
        return _end(t, start, local=True)

    def _binding_is_proof(self, i: int, assign: int) -> bool:
        head = self.tokens[i + 1 : assign]
        rhs = self.tokens[assign + 1 : assign + 33]
        for j in outer_indices(head):
            if head[j].value == ":":
                return self.scope_at(i).proposition(head[j + 1 :], self.binders)
        if self.tokens[assign].value == "|":
            return False
        if contains(self.initial, rhs[0].start):
            # The proof can be just the first operand. Require the same
            # proof range to cover the entire initializer.
            end = self._proof_end(i, assign + 1)
            pos = bisect_right(self.initial, rhs[0].start, key=lambda span: span[0]) - 1
            return self.initial[pos][1] >= self.tokens[end - 1].end
        if proof_head(rhs) is not None or rhs[0].value == "show":
            term = self.tokens[assign + 1 : self._proof_end(i, assign + 1)]
            return proof_value(term) or shown_proof(term, self.scope_at(i), self.binders)
        if self.tokens[i].value == "let" or rhs[0].value not in {"by", "sorry", "admit"}:
            return False
        part = rhs[: _end(rhs, 0)]
        if _annotated_data(part):
            return False
        # A pipeline on a leading placeholder can produce data. Inside
        # a tactic, rewriting or piping is part of the tactic itself.
        if part[0].value != "by" and any(part[k].value in {"|>", "▸"} for k in outer_indices(part)):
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
        if self.semantic.version:
            return
        start = next((k + 1 for k in outer_indices(head[:j]) if head[k].value == ":"), 0)
        if self.scope_at(i).proposition(head[start:j], self.binders):
            end = _end(t, i, local=True)
            self.hide(end, len(t))

    def _continuation(self, i: int, bindings: RecursiveGroups, scopes: LocalScopes) -> int | None:
        if group := bindings.groups.get(i):
            return group[-1].end
        if (sep := _binding_separator(self.tokens, i)) is not None:
            return scopes.body_end(i, sep)
        return None

    def _result_start(self, bindings: RecursiveGroups) -> int:
        """Follow the result through outer parentheses, exact and local bindings."""
        i, end = self.body, len(self.tokens)
        scopes = LocalScopes(self)
        while i < end:
            i, end = value_range(self.tokens, self.pairs, i, end, DATA, self.data)
            if i >= end or self.tokens[i].value not in LOCAL_BINDINGS:
                break
            stop = self._continuation(i, bindings, scopes)
            if stop is None or stop <= i or stop >= end:
                return self.body
            i = stop + int(self.tokens[stop].value == ";")
        if i < end and self.tokens[i].value in {"by", "?"}:
            self.data.add(i)
        return i

    def _ascribed_value(self, i: int) -> bool:
        """A grouped (by … : Nat) can also be an argument to an unknown function."""
        first = i - 1
        while first >= 0 and self.tokens[first].value == "(" and first in self.pairs:
            end = self.pairs[first]
            if (
                end > i + 2
                and self.tokens[end - 2].value == ":"
                and self.tokens[end - 1].value in DATA
            ):
                return True
            if self.pairs.get(first - 1) not in {end + 1, end + 3}:
                break
            first -= 1
        return False

    def _html_term(self, opening: int) -> None:
        """An HTML interpolation requires data. Nested applications can still take proofs."""
        first, end = opening + 1, self.pairs.get(opening, len(self.tokens))
        if (
            first + 1 < end
            and self.tokens[first].value == ".."
            and self.tokens[first + 1].value == "."
        ):
            first += 2
        i, end = value_range(self.tokens, self.pairs, first, end, HTML_DATA, self.data)
        if i < end and self.tokens[i].value == "by":
            self.data.add(i)

    def _step(self, i: int, bindings: RecursiveGroups) -> int:
        t = self.tokens[i]
        if t.value in HINTS:
            return _hint_end(self.tokens, i)
        if i in self.recursive:
            return i + 1
        if t.value in {"have", "let"}:
            return self._hypothesis(i, bindings)
        if t.value == "suffices":
            self._suffices(i)
        elif t.value == "by" and i != self.body and i not in self.data:
            if t.start in self.semantic.data_tactics or contains(self.native, t.start):
                return i + 1
            if not self.semantic.version and self._ascribed_value(i):
                return i + 1
            self.program.uncertain += 1
            return _end(self.tokens, i)
        return i + 1

    def _callbacks(self, bindings: RecursiveGroups, typ: list[Token]) -> None:
        semantic = self.semantic
        if not semantic.version:
            Callbacks(self, bindings).project(typ, self.inherited)
            return
        skipped = _within(semantic.skipped_actions, self.tokens)
        if not skipped:
            return
        # Lean did not type-check these actions. Retain the diagnostic and
        # restrict source inference to arguments entirely inside one skipped sequence.
        local = copy(self)
        local.spans, local.data = [], set()
        local.permutations = []
        Callbacks(local, bindings).project(typ, self.inherited)
        for a, b in local.spans:
            i = bisect_right(skipped, a, key=lambda span: span[0]) - 1
            if i >= 0 and b <= skipped[i][1]:
                self.spans.append((a, b))
        self.data.update(i for i in local.data if contains(skipped, self.tokens[i].start))

    def _delayed_scopes(self, args: Arguments, bindings: RecursiveGroups) -> None:
        for members in bindings.groups.values():
            for member in members:
                args.scopes.local(member.name, member.separator, member.end)
        for i in range(self.body, len(self.tokens)):
            word = self.tokens[i].value
            if word in {"let", "have"} and i not in bindings.groups:
                args.scopes.local(i, _binding_separator(self.tokens, i))
            elif word in {"finally", "refine", "refine'"}:
                args.scopes.subgoals(i)

    def _arguments(
        self, typ: list[Token], tail: list[str], bindings: RecursiveGroups, delayed: bool
    ) -> dict[int, int]:
        args = Arguments(self, _end)
        if delayed:
            self._delayed_scopes(args, bindings)
        result = args.scopes.result(typ, tail, len(self.tokens))
        known = bool(tail and tail[0] in DATA) or bool(result.shape)
        product = "×" in tail or tail[:1] == ["Prod"]
        args.pair_results = self._paths(typ, bindings, product, known)
        start = self._result_start(bindings) if known else self.body
        args.classify(result, start)
        return args.scopes.previous

    def _paths(
        self, typ: list[Token], bindings: RecursiveGroups, product: bool, known: bool
    ) -> bool:
        layout = result_pair(typ, self.props) if known or product else None
        candidates = any(t.value in {"by", "⟨"} for t in self.tokens[self.body :])
        if layout or bindings.pair_bodies or candidates:
            scopes = LocalScopes(self)
            paths = ResultBodies(self, lambda i: self._continuation(i, bindings, scopes), bindings)
            if known or product:
                paths.project(self.body, bindings.where or len(self.tokens), product, layout)
            paths.locals(bindings.pair_bodies)
            paths.annotations()
        return layout is not None

    def _finish(self, bindings: RecursiveGroups) -> list[Span]:
        """Process local bindings and tactics outside already known proof spans."""
        i = 0
        while i < len(self.tokens):
            if i in self.default_ends:
                i = self.default_ends[i]
                continue
            if contains(self.initial, self.tokens[i].start):
                i += 1
                continue
            j = self._step(i, bindings)
            if j > i + 1:
                self.hide(i, j)
            i = j
        return merge_spans(self.spans)

    def regions(self, typ: list[Token], record: Record | None = None) -> list[Span]:
        self.defaults()
        tail = codomain(typ)
        if "×" in tail or tail[:1] == ["Prod"]:
            self._pair()
        bindings = RecursiveGroups(self, self.semantic)
        self.recursive = bindings.project()
        delayed = not self.semantic.version and any(
            t.value in {"finally", "refine", "refine'"} for t in self.tokens
        )
        # Native ranges already include elaborated argument positions, even when
        # implicit parameters are supplied explicitly or reordered by name.
        previous = {}
        if not self.semantic.version:
            explicit_results(self)
            lambda_value(self, self.body, bool(tail and tail[0] in DATA))
            for i, t in enumerate(self.tokens):
                if t.kind == "html_splice":
                    self._html_term(i)
            previous = self._arguments(typ, tail, bindings, delayed)
        self._callbacks(bindings, typ)
        self.initial = merge_spans(self.spans)
        if delayed:
            Delayed(self, self.initial, self.data, self.permutations, previous).project()
            self.initial = merge_spans(self.spans)
        if self.props.variables:
            # Even a local proof can introduce a section parameter. Keep
            # only its free variable names, never proof tokens for scoring.
            self.captured = Captures(self).collect(self.props.variables, bindings)
        spans = self._finish(bindings)
        if record is not None:
            record_operations(self, bindings, self.program, spans, record, typ)
        return spans
