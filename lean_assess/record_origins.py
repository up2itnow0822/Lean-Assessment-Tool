"""Follow a known value input back to its local definition in the same scope."""

from __future__ import annotations

from collections.abc import Iterator

from .case_terms import arms, pattern_parts, separate
from .collection_operands import LayoutReader
from .identifiers import canonical, components
from .model import Token
from .names import Shape
from .records import Projection
from .signature_terms import annotated, application, tactic_result
from .type_arguments import matched_operands, signature_of
from .type_terms import local_binding, ungroup

Span = tuple[int, int]


class Initializers:
    """Key definitions by token position, so a later shadow cannot supply the type."""

    def __init__(self, n: Projection):
        self.n = n
        self.sources: dict[int, Span] = {}
        self.products = LocalProducts(n)
        self.has_tactics = any(t.value in {"by", "sorry", "admit"} for t in n.tokens[n.body :])
        self.enabled = any(t.value in {"⟨", "{", "mk"} for t in n.tokens[n.body :])

    def add(self, binder: int, assign: int, end: int) -> None:
        """Only a bare, untyped local value can borrow a type from its use."""
        if not (self.enabled or self.has_tactics):
            return
        if assign != binder + 1:
            self.products.bind(binder, assign, end)
            return
        if self.n.tokens[binder].kind != "ident":
            return
        if 1 <= end - assign - 1 <= 512:
            self.sources[binder] = (assign + 1, end)

    def include(self, ends: dict[Span, int]) -> Initializers:
        """Use a known binding boundary even if there was no record to index."""
        if self.has_tactics or self.enabled:
            for (start, assign), end in ends.items():
                if (
                    self.n.tokens[start].value in {"let", "have"}
                    and self.n.tokens[assign].value == ":="
                ):
                    self.add(start + 1, assign, end)
        if self.enabled:
            self._alternatives()
        return self

    def _alternatives(self) -> None:
        """A concrete sibling can type an anonymous record in a different arm."""
        remaining = 8 * len(self.n.tokens) + 96
        for first, end in self.sources.values():
            if self.n.tokens[first].value not in {"(", "if", "bif", "match"}:
                continue
            remaining -= end - first
            if remaining < 0:
                break
            term = ungroup(self.n.tokens[first:end])
            choices = [arm.result for arm in arms(term) if arm.result]
            if len(choices) >= 2:
                self._agree(choices)

    def _agree(self, choices: list[list[Token]]) -> None:
        agreed = None
        unknown = []
        for part in choices:
            first, end = self.products.span(part)
            reader = LayoutReader(self.n.scope_at(first), self.n.visible_types(part, first))
            shape = reader.result(part)
            if not shape:
                unknown.append((first, end))
            elif agreed is None:
                agreed = shape
            elif agreed != shape:
                return
        if agreed and agreed.fields:
            for start, stop in unknown:
                self.n.argument(start, stop, False, agreed)

    def roles(self, proofs: set[Span], values: set[Span], ends: dict[Span, int]) -> None:
        if self.has_tactics and self.sources:
            LocalResults(self).project(proofs, values, ends)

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
        if not self.has_tactics or end <= first:
            return None
        if first + 1 == end:
            if target := self._source(first):
                return target
        elif not selects_component(self.n.tokens, first, end):
            return None
        return self.products.select(first, end, self.sources)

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
        if not (self.enabled or self.has_tactics):
            return
        target = self._source(first) if first + 1 == end else None
        if target is None:
            target = self.products.select(first, end, self.sources)
        if target:
            self.n.argument(*target, False, shape)


class LocalResults:
    """Follow only terms that supply the argument itself.

    A direct use can determine a postponed tactic's goal. An arbitrary
    function of that value cannot. Both directions use the same lexical
    binders, with known program uses taking precedence.
    """

    def __init__(self, sources: Initializers):
        self.sources = sources
        self.n = sources.n
        self.index = sources.products.index
        self.remaining = 16 * len(self.n.tokens) + 192

    def _role(self, i: int, typ: list[Token]) -> bool | None:
        if not typ or len(typ) > 96:
            return None
        scope, domain = self.n.scope_at(i).opened_value(typ)
        return scope.role(domain, self.n.visible_types(domain, i))

    def _annotated_locals(
        self, proofs: set[Span], values: set[Span], ends: dict[Span, int]
    ) -> None:
        t = self.n.tokens
        for (start, assign), end in ends.items():
            if not (
                3 < assign - start <= 99 and t[start + 2].value == ":" and t[assign].value == ":="
            ):
                continue
            role = self._role(start, t[start + 3 : assign])
            if role is not None:
                (proofs if role else values).add((assign + 1, end))

    @staticmethod
    def _tactic(term: list[Token]) -> list[list[Token]]:
        if body := tactic_result(term):
            return [body[1]]
        # A single apply step can close the goal with this local itself.
        # Do not extend its role into arguments or subsequent tactics.
        step = term[1:]
        if len(step) == 4 and step[0].value == "{" and step[-1].value == "}":
            step = step[1:-1]
        if len(step) == 2 and step[0].value == "apply" and step[1].kind == "ident":
            return [step[1:]]
        return []

    def _children(self, term: list[Token]) -> list[list[Token]]:
        head = term[0].value
        if head in {"let", "have"} and (binding := local_binding(term)):
            return [binding[-1]]
        if head == "by":
            return self._tactic(term)
        if head in {"if", "bif", "match"}:
            return [arm.result for arm in arms(term)]
        if value := self.sources.products.identity(term):
            return [value]
        return []

    def _terms(self, span: Span, proof: bool) -> Iterator[list[Token]]:
        first, end = span
        if not 0 < end - first <= 512:
            return
        pending = [self.n.tokens[first:end]]
        while pending:
            raw = pending.pop()
            self.remaining -= len(raw)
            if self.remaining < 0:
                return
            term, typ = annotated(raw)
            if not term:
                continue
            if typ and self._role(self.index[term[0].start], typ) is not proof:
                continue
            yield term
            pending.extend(self._children(term))

    def _linked(self, roots: set[Span], proof: bool, data: set[Span]) -> set[Span]:
        pending = sorted(roots, reverse=True)
        visited = set()
        sources = set()
        parents: dict[Span, set[Span]] = {}
        delayed = set()
        while pending and self.remaining > 0:
            span = pending.pop()
            if span in visited or span in data:
                continue
            visited.add(span)
            for term in self._terms(span, proof):
                if term[0].value in {"by", "sorry", "admit"}:
                    delayed.add(span)
                target = self.sources.scalar(*self.sources.products.span(term))
                if target and target not in data:
                    parents.setdefault(target, set()).add(span)
                    sources.add(target)
                    pending.append(target)
        if not proof:
            return sources
        return sources.intersection(_ancestors(parents, delayed))

    def project(self, proofs: set[Span], values: set[Span], ends: dict[Span, int]) -> None:
        self._annotated_locals(proofs, values, ends)
        data = self._linked(values, False, set())
        values.update(data)
        for a, b in self._linked(proofs, True, data):
            self.n.hide(a, b)


def _ancestors(parents: dict[Span, set[Span]], delayed: set[Span]) -> set[Span]:
    """Only mask aliases that lead to an actual delayed proof."""
    pending = list(delayed)
    while pending:
        for span in parents.get(pending.pop(), ()):
            if span not in delayed:
                delayed.add(span)
                pending.append(span)
    return delayed


_SELECT = {"fst": 0, "1": 0, "snd": 1, "2": 1}
_PAIRS = {"Prod.mk", "_root_.Prod.mk", "PProd.mk", "_root_.PProd.mk"}
Path = tuple[int, ...]


def selects_component(tokens: list[Token], first: int, end: int) -> bool:
    """Grouped receivers and numeric projections use a separate dot token."""
    return end - first >= 3 and tokens[end - 2].value == "." and tokens[end - 1].value in _SELECT


def _paths(items: list[list[Token]]) -> Iterator[tuple[list[Token], Path]]:
    """Lean nests larger tuples on the right."""
    for i, item in enumerate(items):
        last = i == len(items) - 1
        yield item, (1,) * i + (() if last else (0,))


class LocalProducts:
    """Trace a field only as far as a concrete product component.

    The halves need not have the same field order. In particular, the
    first member's expected type says nothing about the second member,
    or even about similarly named projections on non-products.
    """

    def __init__(self, n: Projection):
        self.n = n
        self.patterns: dict[int, tuple[Span, Path]] = {}
        self.remaining = 16 * len(n.tokens) + 192
        self.index = {t.start: i for i, t in enumerate(n.tokens)}

    def bind(self, first: int, assign: int, end: int) -> None:
        if not 2 <= assign - first <= 96 or self.n.tokens[assign].value != ":=":
            return
        pattern = self.n.tokens[first:assign]
        if pattern[0].value not in {"(", "⟨"} | _PAIRS:
            return
        pending: list[tuple[list[Token], Path]] = [(pattern, ())]
        while pending:
            term, path = pending.pop()
            if len(term) == 1 and term[0].kind == "ident":
                if path:
                    self.patterns[self.index[term[0].start]] = ((assign + 1, end), path)
                continue
            name, fields = pattern_parts(term)
            if name in {",", "⟨"} | _PAIRS and len(fields) >= 2:
                for child, steps in _paths(fields):
                    pending.append((child, path + steps))

    def _variable(self, t: Token, path: Path, sources: dict[int, Span]) -> tuple[Span, Path] | None:
        binder = self.n.local_binder(t)
        if binder is None:
            return None
        parts = components(canonical(t.value))
        name, suffix = next(parts, None), tuple(parts)
        if name != canonical(self.n.tokens[binder].value) or any(s not in _SELECT for s in suffix):
            return None
        path = tuple(_SELECT[s] for s in suffix) + path
        if binder in self.patterns:
            span, prefix = self.patterns[binder]
            return span, prefix + path
        if binder in sources and path:
            return sources[binder], path
        return None

    def identity(self, term: list[Token]) -> list[Token]:
        if not 1 < len(term) <= 96:
            return []
        first = self.index[term[0].start]
        scope = self.n.scope_at(first)
        if not (call := scope._identity_call(term)):
            return []
        if call.name == "id" and any(
            t.kind == "ident" and canonical(t.value) == "id" and self.n.local_binder(t) is not None
            for t in term
        ):
            return []
        return scope._identity(term, self.n.visible_types(term, first))

    def _constructor(self, term: list[Token]) -> list[list[Token]]:
        if len(term) > 96 or not (call := application(term)):
            return []
        if call.name not in _PAIRS:
            return []
        first = self.index[term[0].start]
        scope = self.n.scope_at(first)
        if scope._visible(call.name) or not (sig := signature_of(call.name, None)):
            return []
        pairs = matched_operands(sig.slots, call.args, call.explicit)
        return [part for slot, part in pairs if not slot.implicit]

    def _pair(self, term: list[Token], path: Path) -> tuple[Span, Path] | None:
        if inner := self.identity(term):
            return self.span(inner), path
        parts = separate(term)
        if len(parts) == 1:
            parts = self._constructor(term)
        if len(parts) < 2 or not all(parts):
            return None
        for part, steps in _paths(parts):
            if path[: len(steps)] == steps:
                return self.span(part), path[len(steps) :]
        return None

    def span(self, term: list[Token]) -> Span:
        return self.index[term[0].start], self.index[term[-1].start] + 1

    def _step(
        self, term: list[Token], path: Path, sources: dict[int, Span]
    ) -> tuple[Span, Path] | None:
        if len(term) == 1 and term[0].kind == "ident":
            return self._variable(term[0], path, sources)
        if selects_component(term, 0, len(term)):
            return self.span(term[:-2]), (_SELECT[term[-1].value],) + path
        if path:
            return self._pair(term, path)
        return None

    def select(self, first: int, end: int, sources: dict[int, Span]) -> Span | None:
        path: Path = ()
        for _ in range(48):
            if not 0 < end - first <= 512 or len(path) > 96:
                break
            self.remaining -= end - first
            if self.remaining < 0:
                break
            term, _ = annotated(self.n.tokens[first:end])
            if not (step := self._step(term, path, sources)):
                break
            (a, b), path = step
            # Prod.mk's second argument can share the application's
            # final token. A component must still start later or end earlier.
            if a <= first and b >= end:
                break
            if not path:
                return a, b
            first, end = a, b
        return None
