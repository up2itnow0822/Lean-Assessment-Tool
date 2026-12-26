"""Project embedded proof terms, retaining tactic blocks with data goals."""

from __future__ import annotations

from bisect import bisect_right
from copy import copy
from dataclasses import dataclass, field, replace

from .application_terms import direct_hole
from .applications import Signature
from .argument_defaults import initializers, local_defaults
from .arguments import Arguments, lambda_value
from .callbacks import Callbacks
from .delayed import Delayed
from .domain_names import TypeScopes
from .free_names import Captures
from .lexer import CLOSE
from .local_scopes import LocalScopes
from .local_terms import (
    binding_separator,
    grouped_value,
    proof_head,
    term_end,
    uncertain_hypothesis,
)
from .local_types import LocalTypes
from .model import Program, Semantic, Span, Token, contains, merge_spans, within
from .names import Declaration, Exports, Record, Shape
from .pair_fields import result_pair
from .prop_types import PropNames
from .recursion import RecursiveGroups
from .recursive_layout import RECURSION_HINTS
from .references import record_operations
from .resolution import DATA
from .result_bodies import ResultBodies
from .show_terms import explicit_results, shown_proof
from .syntax import LOCAL_BINDINGS, outer_indices
from .term_opens import TermOpens, opened_span
from .type_terms import codomain, matching_pairs, value_range

HTML_DATA = DATA | {"Html", "Lean.Html"}


def _hint_end(tokens: list[Token], i: int) -> int:
    for j in range(i + 1, len(tokens)):
        if tokens[j].line > tokens[i].line and tokens[j].column <= tokens[i].column:
            return j
        if tokens[j].value in CLOSE and tokens[j].line == tokens[i].line:
            return term_end(tokens, i)
    return len(tokens)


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
    parameters_end: int = 0
    inherited: dict[str, Signature] | None = None
    deferred: bool = False
    field_types: dict[int, int] = field(default_factory=dict)

    def __post_init__(self):
        # autoParam tactic syntax only elaborates at the call site.
        self.semantic = Semantic() if self.deferred else self.program.semantic
        self.pairs = matching_pairs(self.tokens)
        self.receiver_bindings: dict[int, Declaration] = {}
        self.type_scopes = TypeScopes.read(self.tokens, self.pairs, self.body, self.field_types)
        self._initializer_limits: dict[int, int] | None = None
        self.expression_scopes: dict[int, PropNames] = {}
        self.open_labels: set[int] = set()
        self.open_terms: set[int] = set()
        TermOpens(self).index()
        self.result_end, helpers = len(self.tokens), None
        if any(t.value == "where" for t in self.tokens):
            self.result_end, helpers = RecursiveGroups(self, self.semantic).leading_bindings()
        self.local_types = LocalTypes(self, helpers)
        self.hypotheses = LocalScopes(self)
        self.permutations: list[list[tuple[int, int]]] = []
        self.recursive: set[int] = set()
        self.captured: set[str] = set()
        self.native = within(self.semantic.terms, self.tokens)
        self.spans.extend(self.native)

    @property
    def initializer_limits(self) -> dict[int, int]:
        """Share the same lexical boundaries across all analyses of this declaration."""
        if self._initializer_limits is None:
            self._initializer_limits = LocalScopes(self).initializer_limits()
        return self._initializer_limits

    def scope_at(self, index: int) -> PropNames:
        outer = self.props if index < self.body else self.implementation
        return self.expression_scopes.get(index, outer)

    def helper_arguments(self, separator: int) -> Exports:
        """The concrete receivers passed to an untyped trailing helper."""
        return self.local_types.arguments.get(separator, {})

    def helper_parameter(self, token: Token) -> Declaration | None:
        """Parameters of a trailing helper are local to its own implementation."""
        return self.local_types.parameters.get(token.start)

    def local_binder(self, token: Token) -> int | None:
        return self.local_types.uses.get(token.start)

    def visible_types(self, term: list[Token], before: int) -> Exports:
        """Use lexical names at the annotation, before adding its own parameters."""
        return self.local_types.context(term, before=before)

    def hide(self, a: int, b: int) -> None:
        if a < b:
            self.spans.append((self.tokens[a].start, self.tokens[b - 1].end))

    def defaults(self, result: list[Token]) -> None:
        """Review each default as a term in the scope of earlier parameters."""
        self.default_ends: dict[int, int] = {}
        for scope, binder, first, end, typ in initializers(self, result):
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
            self.program.argument_defaults.update(t.start for t in self.tokens[first:end])
            # A parenthesized optParam value also needs a neutral separator.
            # Its carrier or label belongs to the enclosing expression.
            separator = replace(self.tokens[first - 1], value=":=", kind="symbol")
            sub = Nested(
                self.program,
                [separator, *self.tokens[first:end]],
                1,
                self.props,
                self.props,
                scope.local,
                inherited=scope.callbacks,
                deferred=self.tokens[first].value == "by",
            )
            self.spans.extend(sub.regions(typ, Record()))

    def argument(self, first: int, end: int, proof: bool, shape: Shape | None = None) -> None:
        if first >= end:
            return
        if proof:
            self.hide(first, end)
            return
        if end <= self.body and (hole := direct_hole(self.tokens[first:end])):
            self.program.signature_holes.add(hole.start)
        if shape and self.tokens[first].value in {"⟨", "{", "("}:
            Arguments(self, term_end).supplied(first, end, shape)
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
        assign = binding_separator(tokens, i)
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
        # Begin at the assignment. A comma in a quantified hypothesis
        # belongs to its type. The value can have commas of its own,
        # including witness lists, braced tactics and constructor terms.
        t = self.tokens
        if t[rhs].value == "by" and rhs + 1 < len(t) and t[rhs + 1].value != "{":
            return term_end(t, rhs, binding=t[start])
        end = self.hypotheses.body_end(start, rhs - 1)
        return rhs - 1 if end is None else end

    def _binding_is_proof(self, i: int, assign: int) -> bool:
        head = self.tokens[i + 1 : assign]
        rhs = self.tokens[assign + 1 : assign + 33]
        for j in outer_indices(head):
            if head[j].value == ":":
                return self.local_types.role(i, head[j + 1 :]) is True
        if self.tokens[assign].value == "|":
            return False
        if contains(self.initial, rhs[0].start) or proof_head(rhs) is not None:
            return self._whole_evidence(assign + 1, self._proof_end(i, assign + 1))
        if self.local_types.evidence_head(assign + 1, rhs) and self._whole_evidence(
            assign + 1, self._proof_end(i, assign + 1)
        ):
            return True
        if not uncertain_hypothesis(self.tokens[i].value, rhs) or i in self.returned_data:
            return False
        self.program.uncertain += 1
        return True

    def proof_term(self, first: int, end: int) -> bool:
        """Resolve a proof head at its use, after intervening local bindings."""
        if end - first <= 96:
            return self.local_types.returned_proof(first, end)
        return self.local_types.proof_reference(first, self.tokens[first:end])

    def _whole_evidence(self, first: int, end: int) -> bool:
        first, end = opened_span(self, first, end)
        term = self.tokens[first:end]
        if not term:
            return False
        if contains(self.initial, term[0].start):
            # A proof may just be the first operand of a computation.
            pos = bisect_right(self.initial, term[0].start, key=lambda span: span[0]) - 1
            return self.initial[pos][1] >= term[-1].end
        return self.proof_term(first, end) or shown_proof(
            term, self.scope_at(first), self.binders, self.local_types
        )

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
        if self.local_types.role(i, head[start:j]):
            end = term_end(t, i, local=True)
            self.hide(end, len(t))

    def _continuation(self, i: int, bindings: RecursiveGroups, scopes: LocalScopes) -> int | None:
        if group := bindings.groups.get(i):
            return group[-1].end
        if (sep := binding_separator(self.tokens, i)) is not None:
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
        if t.value in RECURSION_HINTS:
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
            if not self.semantic.version and grouped_value(
                self.tokens, self.pairs, i, self.scope_at(i)
            ):
                return i + 1
            self.program.uncertain += 1
            return term_end(self.tokens, i)
        return i + 1

    def _callbacks(self, bindings: RecursiveGroups, typ: list[Token]) -> None:
        semantic = self.semantic
        if not semantic.version:
            Callbacks(self, bindings).project(typ, self.inherited)
            return
        skipped = within(semantic.skipped_actions, self.tokens)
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
                args.scopes.local(i, binding_separator(self.tokens, i))
            elif word in {"finally", "refine", "refine'"}:
                args.scopes.subgoals(i)

    def _arguments(
        self, typ: list[Token], tail: list[str], bindings: RecursiveGroups, delayed: bool
    ) -> dict[int, int]:
        args = Arguments(self, term_end)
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

    def _signature(self, typ: list[Token]) -> list[str]:
        """Project default values before visiting the body."""
        self.defaults(typ)
        local_defaults(self, self.semantic.proof_defaults)
        tail = codomain(typ)
        if "×" in tail or tail[:1] == ["Prod"]:
            self._pair()
        return tail

    def regions(self, typ: list[Token], record: Record | None = None) -> list[Span]:
        tail = self._signature(typ)
        bindings = RecursiveGroups(self, self.semantic)
        self.recursive = bindings.project(record)
        delayed = not self.semantic.version and any(
            t.value in {"finally", "refine", "refine'"} for t in self.tokens
        )
        # Native ranges already include elaborated argument positions, even when
        # implicit parameters are supplied explicitly or reordered by name.
        previous = {}
        self.returned_data = explicit_results(self, self.local_types, bool(self.semantic.version))
        if not self.semantic.version:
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
