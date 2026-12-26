"""Follow a known value input back to its local definition in the same scope."""

from __future__ import annotations

from collections.abc import Iterator
from functools import cached_property

from .case_terms import arms
from .collection_operands import LayoutReader
from .domain_names import label
from .free_names import Captures
from .identifiers import canonical
from .model import Token
from .names import Shape
from .pair_fields import LocalProducts, selects_component
from .pair_steps import LocalSteps
from .record_calls import Bindings, Returned, ReturnedLocals
from .records import Projection
from .signature_terms import annotated, tactic_result
from .syntax import outer_indices
from .type_terms import local_binding, ungroup

Span = tuple[int, int]


class Initializers:
    """Key definitions by token position, so a later shadow cannot supply the type."""

    def __init__(self, n: Projection):
        self.n = n
        self.sources: dict[int, Span] = {}
        self.functions: dict[int, tuple[list[Token], Span]] = {}
        self.products = LocalProducts(n)
        self.trace_results = any(t.value in {"by", "sorry", "admit"} for t in n.tokens[n.body :])
        self.enabled = any(t.value in {"⟨", "{", "mk"} for t in n.tokens[n.body :])

    def add(self, binder: int, assign: int, end: int) -> None:
        """Only a bare, untyped local value can borrow a type from its use."""
        if not (self.enabled or self.trace_results):
            return
        if assign != binder + 1:
            self.products.bind(binder, assign, end)
            self._helper(binder, assign, end)
            return
        if self.n.tokens[binder].kind != "ident":
            return
        if 1 <= end - assign - 1 <= 512:
            self.sources[binder] = (assign + 1, end)

    def _helper(self, binder: int, assign: int, end: int) -> None:
        if not 2 <= assign - binder < end - binder <= 96:
            return
        if self.n.tokens[binder].kind != "ident":
            return
        head = self.n.tokens[binder + 1 : assign]
        cut = next((i for i in outer_indices(head) if head[i].value == ":"), len(head))
        if cut:
            self.functions[binder] = head[:cut], (assign + 1, end)

    def include(self, ends: dict[Span, int]) -> Initializers:
        """Use a known binding boundary even if there was no record to index."""
        if self.trace_results or self.enabled:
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
        if not self.trace_results and not (proofs and ends):
            return
        has_lambda = any(t.value in {"fun", "λ"} for t in self.n.tokens)
        if not self.trace_results:
            # A saved function can supply evidence without any tactic syntax.
            self.trace_results = True
            if not self.enabled:
                self.include(ends)
            if not self.functions and not has_lambda:
                return
        if any((self.sources, self.functions, self.products.typed, has_lambda)):
            LocalResults(self).project(proofs, values, ends)

    def binder(self, token: Token) -> int | None:
        """In 'case h => exact h' the goal tag does not introduce a new h."""
        i = self.n.local_binder(token)
        t = self.n.tokens
        if (
            i
            and i + 1 < len(t)
            and t[i - 1].value in {"case", "case'"}
            and t[i + 1].value == "=>"
            and label(t, i)
        ):
            return self.n.local_binder(t[i])
        return i

    def _source(self, i: int) -> Span | None:
        t = self.n.tokens[i]
        if not self.sources or t.kind != "ident":
            return None
        binder = self.binder(t)
        if binder is None or binder not in self.sources:
            return None
        # A projection such as x.fee has its own type, distinct from x.
        if canonical(self.n.tokens[binder].value) != canonical(t.value):
            return None
        start, end = self.sources[binder]
        return (start, end) if end <= i else None

    def scalar(self, first: int, end: int) -> Span | None:
        """Never give the type of a projection or function result to its receiver."""
        if not self.trace_results or end <= first:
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
        if not (self.enabled or self.trace_results):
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
        self.calls = ReturnedLocals(sources)
        self.tactics = LocalSteps(self.calls)
        self.aliases: dict[Span, list[int]] = {}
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
        for start, end in self.sources.sources.values():
            if end - start <= 96 and t[start].value in {"(", "show"}:
                _, typ = annotated(t[start:end])
                role = self._role(start, typ)
                if role is not None:
                    (proofs if role else values).add((start, end))

    def _children(self, term: list[Token], proof: bool) -> Returned:
        head = term[0].value
        if head in {"let", "have"} and (binding := local_binding(term)):
            return [binding[-1]], ()
        if head == "by":
            return self.tactics.results(term, proof), ()
        if head in {"if", "bif", "match"}:
            return [arm.result for arm in arms(term)], ()
        if value := self.sources.products.identity(term):
            return [value], ()
        return self.calls.uses(term, proof)

    def _terms(
        self, span: Span, proof: bool, data: set[Span], bindings: Bindings
    ) -> Iterator[tuple[Span, Span | None, Bindings]]:
        first, end = span
        if not 0 < end - first <= 512:
            return
        pending = [(self.n.tokens[first:end], bindings)]
        while pending:
            raw, bound = pending.pop()
            self.remaining -= len(raw)
            if self.remaining < 0:
                return
            term, typ = annotated(raw)
            if not term:
                continue
            if typ and self._role(self.index[term[0].start], typ) is not proof:
                continue
            result = self.sources.products.span(term)
            if result[0] < first or result[1] > end:
                # A saved closure's body can have private bindings of its own.
                # Link that complete expression just like any other initializer.
                yield result, result, bound
                continue
            target, caller = self._target(result, proof, data, bound)
            yield result, target, caller
            children, extra = self._children(term, proof)
            if len(bound) + len(extra) <= 96:
                pending.extend((child, bound + extra) for child in children)

    def _postponed(self, span: Span) -> bool:
        """A numeral, an annotated value and an arbitrary tactic cannot supply evidence."""
        a, b = span
        term, typ = annotated(self.n.tokens[a:b])
        if typ or not term or term[0].value != "by" or not (result := tactic_result(term)):
            return False
        body = ungroup(result[1])
        if len(body) == 1 and body[0].value in {"sorry", "admit"}:
            return True
        return bool(body) and self.n.proof_term(*self.sources.products.span(body))

    def _alias(self, span: Span) -> Token | None:
        """Only plain forwarding leaves the type of a delayed premise unconstrained."""
        term = self.n.tokens[slice(*span)]
        for _ in range(12):
            term = ungroup(term)
            if not term or len(term) > 96:
                break
            if len(term) == 1 and term[0].kind == "ident":
                return term[0]
            if step := tactic_result(term):
                term = step[1]
            elif term[0].value == "by":
                term = self.tactics.forwarded(term)
            elif binding := local_binding(term):
                term = binding[-1]
            elif any(t.value in {"@", ":=", ":"} for t in term):
                break
            else:
                term = self.sources.products.identity(term) or self.calls.unary(term)
        return None

    def _forwarders(self, ignored: set[int]) -> dict[int, int]:
        """Rebinding a name does not count as reading the earlier value."""
        t = self.n.tokens
        sources = self.sources.sources
        aliases: dict[int, int] = {}
        for binder in sorted(sources):
            if not (token := self._alias(sources[binder])):
                continue
            target = self.sources.binder(token)
            if (
                target is not None
                and target in sources
                and canonical(t[target].value) == canonical(token.value)
            ):
                root = aliases.get(target, target)
                aliases[binder] = root
                self.aliases.setdefault(sources[root], []).append(binder)
                ignored.add(self.index[token.start])
        return aliases

    @cached_property
    def _uses(self) -> dict[int, set[int]]:
        """Follow aliases so a written use in a list, operator or call stays visible."""
        t = self.n.tokens
        sources = self.sources.sources
        ignored = (
            sources.keys() | self.sources.functions.keys() | self.sources.products.typed.keys()
        )
        aliases = self._forwarders(ignored)
        uses: dict[int, set[int]] = {alias: set() for alias in aliases}
        for i in range(self.n.body, len(t)):
            if t[i].kind != "ident" or i in ignored:
                continue
            binder = self.sources.binder(t[i])
            if binder is not None and binder in sources and not label(t, i):
                uses.setdefault(aliases.get(binder, binder), set()).add(i)
        return uses

    def _premise(self, index: int, data: set[Span]) -> Span | None:
        self.remaining -= len(self.n.tokens)
        if self.remaining < 0:
            return None
        scopes = Captures(self.n)
        match = None
        for binder, span in self.sources.sources.items():
            if span[1] > index or span in data or binder in self._uses:
                continue
            self.remaining -= span[1] - span[0]
            if self.remaining < 0:
                return None
            if not self._postponed(span):
                continue
            bounds = scopes._local(binder)
            if bounds and bounds[0] <= index < bounds[1]:
                if match:
                    return None
                match = self._latest(span, index, scopes)
        return match

    def _latest(self, span: Span, index: int, scopes: Captures) -> Span:
        """Start at the last visible alias so its proof work is included as well."""
        for binder in reversed(self.aliases.get(span, [])):
            bounds = scopes._local(binder)
            if bounds and bounds[0] <= index < bounds[1]:
                return self.sources.sources[binder]
        return span

    def _actual(self, span: Span, bound: Bindings) -> tuple[Span, Bindings] | None:
        if bound and span[0] + 1 == span[1]:
            token = self.n.tokens[span[0]]
            binder = self.sources.binder(token)
            for i in range(len(bound) - 1, -1, -1):
                formal, actual = bound[i]
                if formal == binder and canonical(token.value) == canonical(
                    self.n.tokens[formal].value
                ):
                    return actual, bound[:i]
        return None

    def _target(
        self, span: Span, proof: bool, data: set[Span], bound: Bindings
    ) -> tuple[Span | None, Bindings]:
        if proof and span[0] in self.tactics.assumptions:
            return self._premise(span[0], data), bound
        if actual := self._actual(span, bound):
            return actual
        source = self.sources.scalar(*span)
        if proof and source and span[0] in self.tactics.trials:
            binder = self.sources.binder(self.n.tokens[span[0]])
            if binder is None or self._uses.get(binder) != {span[0]} or not self._postponed(source):
                return None, bound
        return source, bound

    def _delayed(self, span: Span, proof: bool) -> bool:
        # A direct proof use gives the whole saved closure its role.
        return (proof and span in self.calls.closures) or self.n.tokens[span[0]].value in {
            "by",
            "sorry",
            "admit",
        }

    def _linked(self, roots: set[Span], proof: bool, data: set[Span]) -> set[Span]:
        pending: list[tuple[Span, Bindings]] = [(r, ()) for r in sorted(roots, reverse=True)]
        visited = set()
        sources = set()
        parents: dict[Span, set[Span]] = {}
        delayed = set()
        while pending and self.remaining > 0:
            span, bound = pending.pop()
            if (span, bound) in visited or span in data:
                continue
            visited.add((span, bound))
            for result, target, caller in self._terms(span, proof, data, bound):
                if result not in data and self._delayed(result, proof):
                    delayed.update((span, result))
                    sources.add(result)
                if target and target not in data:
                    parents.setdefault(target, set()).add(span)
                    sources.add(target)
                    pending.append((target, caller))
        if not proof:
            return sources
        return sources.intersection(_ancestors(parents, delayed))

    def project(self, proofs: set[Span], values: set[Span], ends: dict[Span, int]) -> None:
        self._annotated_locals(proofs, values, ends)
        data = self._linked(values, False, set())
        values.update(data)
        linked = self._linked(proofs, True, data)
        for body, initializers in self.calls.closures.items():
            if body in linked:
                linked.update(initializers - data)
        for a, b in linked:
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
