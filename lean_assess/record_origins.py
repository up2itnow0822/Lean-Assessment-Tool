"""Follow a known value input back to its local definition in the same scope."""

from __future__ import annotations

from .identifiers import canonical
from .model import Token
from .names import Shape
from .records import Projection
from .signature_terms import annotated, tactic_result
from .type_terms import local_binding, ungroup

Span = tuple[int, int]


class Initializers:
    """Key definitions by token position, so a later shadow cannot supply the type."""

    def __init__(self, n: Projection):
        self.n = n
        self.sources: dict[int, Span] = {}
        self.has_tactics = any(t.value in {"by", "sorry", "admit"} for t in n.tokens[n.body :])
        self.enabled = any(t.value in {"⟨", "{", "mk"} for t in n.tokens[n.body :])

    def add(self, binder: int, assign: int, end: int) -> None:
        """Only a bare, untyped local value can borrow a type from its use."""
        if not (self.enabled or self.has_tactics) or self.n.tokens[binder].kind != "ident":
            return
        if assign != binder + 1:
            return
        if 1 <= end - assign - 1 <= 512:
            self.sources[binder] = (assign + 1, end)

    def include(self, ends: dict[Span, int]) -> Initializers:
        """Use a known binding boundary even if there was no record to index."""
        if self.has_tactics:
            for (start, assign), end in ends.items():
                if (
                    self.n.tokens[start].value in {"let", "have"}
                    and self.n.tokens[assign].value == ":="
                ):
                    self.add(start + 1, assign, end)
        return self

    def proofs(self, proofs: set[Span], values: set[Span], ends: dict[Span, int]) -> None:
        if self.has_tactics and self.sources:
            ProofUses(self, values).project(proofs, ends)

    def _source(self, i: int) -> Span | None:
        t = self.n.tokens[i]
        if not self.sources or t.kind != "ident":
            return None
        binder = self.n.local_binder(t)
        if binder is None or binder not in self.sources:
            return None
        # A projection such as x.fee has its own type, distinct from x.
        if canonical(self.n.tokens[binder].value) != canonical(t.value):
            return None
        start, end = self.sources[binder]
        return (start, end) if end <= i else None

    def scalar(self, first: int, end: int) -> Span | None:
        """Never give the type of a projection or function result to its receiver."""
        if self.has_tactics and first + 1 == end:
            return self._source(first)
        return None

    def relevant(self, start: int, stop: int) -> bool:
        """Keep layout inference local to small calls with possible record operands."""
        if not self.enabled or not 1 < stop - start <= 512:
            return False
        for i in range(start, stop):
            if self.n.tokens[i].value in {"⟨", "{", "mk"} or self._source(i):
                return True
        return False

    def follow(self, first: int, end: int, shape: Shape) -> None:
        """Queue an earlier definition on the same worklist used for record fields."""
        if first + 1 == end and (target := self._source(first)):
            self.n.argument(*target, False, shape)


class ProofUses:
    """Only a direct proof argument can identify the goal of a delayed local tactic."""

    def __init__(self, sources: Initializers, values: set[Span]):
        self.sources = sources
        self.n = sources.n
        self.remaining = 8 * len(self.n.tokens) + 96
        self.data = {target for a, b in values if b == a + 1 and (target := sources._source(a))}
        self.index = {t.start: i for i, t in enumerate(self.n.tokens)}

    def _proof(self, i: int, typ: list[Token]) -> bool:
        if not typ or len(typ) > 96:
            return False
        scope, domain = self.n.scope_at(i).opened_value(typ)
        return scope.role(domain, self.n.visible_types(domain, i)) is True

    def _returned(self, span: Span) -> list[Token]:
        """Read a tail only. A helper's own inputs need their own types."""
        first, end = span
        if not 0 < end - first <= 512:
            return []
        term = self.n.tokens[first:end]
        while term:
            self.remaining -= len(term)
            if self.remaining < 0:
                break
            term, typ = annotated(term)
            if typ and not self._proof(first, typ):
                break
            if term and term[0].value in {"let", "have"} and (binding := local_binding(term)):
                term = binding[-1]
            else:
                return term
        return []

    def _earlier(self, term: list[Token]) -> Span | None:
        """A proof computed from x is different from a proof supplied directly by x."""
        if len(term) != 1 or term[0].kind != "ident":
            return None
        return self.sources._source(self.index[term[0].start])

    def _use(self, first: int, end: int) -> None:
        term = self._returned((first, end))
        if not term:
            return
        if term[0].value == "by" and (body := tactic_result(term)) and not body[0]:
            term = ungroup(body[1])
        chain = []
        while (source := self._earlier(term)) and source not in self.data:
            chain.append(source)
            term = self._returned(source)
            if not term:
                break
            if term[0].value in {"by", "sorry", "admit"}:
                for a, b in chain:
                    self.n.hide(a, b)
                break

    def project(self, proofs: set[Span], ends: dict[Span, int]) -> None:
        uses = set(proofs)
        t = self.n.tokens
        for (start, assign), end in ends.items():
            if (
                assign > start + 3
                and t[start + 2].value == ":"
                and t[assign].value == ":="
                and self._proof(start, t[start + 3 : assign])
            ):
                uses.add((assign + 1, end))
        for first, end in sorted(uses):
            if self.remaining <= 0:
                return
            self._use(first, end)
