"""Follow a known value input back to its local definition in the same scope."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import Call, actuals, atomic_arguments, read_binders
from .case_terms import arms
from .collection_operands import LayoutReader
from .free_names import Captures
from .identifiers import canonical
from .lambda_applications import invoke
from .model import Token
from .names import Shape
from .pair_fields import LocalProducts, selects_component
from .records import Projection
from .signature_terms import annotated, application, tactic_result
from .syntax import outer_indices
from .type_arguments import matched_operands
from .type_terms import lambda_arrow, local_binding, ungroup

Span = tuple[int, int]


class Initializers:
    """Key definitions by token position, so a later shadow cannot supply the type."""

    def __init__(self, n: Projection):
        self.n = n
        self.sources: dict[int, Span] = {}
        self.functions: dict[int, tuple[list[Token], Span]] = {}
        self.products = LocalProducts(n)
        self.has_tactics = any(t.value in {"by", "sorry", "admit"} for t in n.tokens[n.body :])
        self.enabled = any(t.value in {"⟨", "{", "mk"} for t in n.tokens[n.body :])

    def add(self, binder: int, assign: int, end: int) -> None:
        """Only a bare, untyped local value can borrow a type from its use."""
        if not (self.enabled or self.has_tactics):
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
        if not self.has_tactics or not 2 <= assign - binder < end - binder <= 96:
            return
        if self.n.tokens[binder].kind != "ident":
            return
        head = self.n.tokens[binder + 1 : assign]
        cut = next((i for i in outer_indices(head) if head[i].value == ":"), len(head))
        if cut:
            self.functions[binder] = head[:cut], (assign + 1, end)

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
        if self.has_tactics and (
            self.sources
            or self.functions
            or self.products.typed
            or any(t.value in {"fun", "λ"} for t in self.n.tokens)
        ):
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


class ReturnedLocals:
    """Follow the result of a small, completely applied helper in the current scope."""

    def __init__(self, sources: Initializers):
        self.sources = sources
        self.n = sources.n
        self.index = sources.products.index

    def _forwarded(self, term: list[Token]) -> str:
        """An unshadowed identity or direct tactic result can still name the parameter."""
        for _ in range(12):
            term, _ = annotated(term)
            if not term:
                break
            if len(term) == 1 and term[0].kind == "ident":
                return canonical(term[0].value)
            if term[0].value == "by":
                step = tactic_result(term)
                if not step or step[0]:
                    break
                term = step[1]
            elif child := self.sources.products.identity(term):
                term = child
            else:
                break
        return ""

    def _returned(
        self, body: list[Token], inputs: list[tuple[str, list[Token]]]
    ) -> list[list[Token]]:
        # The result can have a tactic of its own as well as forwarding an
        # actual argument. Resolve each, keeping the formal's lexical scope.
        if key := self._forwarded(body):
            for name, arg in reversed(inputs):
                if canonical(name) == key:
                    return [body, arg]
        return [body]

    def _apply(self, head: list[Token], body: list[Token], call: Call) -> list[list[Token]]:
        names, _ = read_binders(head)
        bound = list(actuals(names, call.args))
        if len(names) == len(call.args) == len(bound):
            return self._returned(body, bound)
        return []

    def _local(self, binder: int, call: Call) -> list[list[Token]]:
        if canonical(self.n.tokens[binder].value) != call.name:
            return []
        if call.explicit or not atomic_arguments(call.args):
            return []
        if entry := self.sources.functions.get(binder):
            head, (a, b) = entry
            return self._apply(head, self.n.tokens[a:b], call)
        src = self.sources.sources.get(binder) or self.sources.products.typed.get(binder)
        return self._stored(src, call) if src else []

    def _stored(self, src: Span, call: Call) -> list[list[Token]]:
        first, end = src
        if not 0 < end - first <= 96:
            return []
        term, _ = annotated(self.n.tokens[first:end])
        if not term:
            return []
        head = canonical(term[0].value)
        if head in {"fun", "λ"} and (cut := lambda_arrow(term[1:])):
            return self._apply(term[1 : cut + 1], term[cut + 2 :], call)
        if len(term) == len(call.args) == 1 and head in {"id", "_root_.id"}:
            pos = self.index[term[0].start]
            if (
                self.n.local_binder(term[0]) is None
                and self.n.scope_at(pos).operation(head, self.n.visible_types(term, pos)) == "id"
            ):
                return [call.args[0]]
        return []

    def uses(self, term: list[Token], proof: bool) -> list[list[Token]]:
        if not 1 < len(term) <= 96:
            return []
        scope = self.n.scope_at(self.index[term[0].start])
        if grouped := invoke(scope, term):
            params, body, rest = grouped
            if rest:
                return []
            return self._returned(body, [(k, a) for k, _, a in params])
        if not (call := application(term)) or not call.args:
            return []
        return self._named(term, call, proof)

    def _named(self, term: list[Token], call: Call, proof: bool) -> list[list[Token]]:
        token = next((t for t in term if canonical(t.value) == call.name), None)
        if token is None:
            return []
        if (binder := self.n.local_binder(token)) is not None:
            return self._local(binder, call)
        if not proof:
            return []
        index = self.index[token.start]
        local = self.n.visible_types([token], index)
        decl = self.n.scope_at(index)._head(call.name, local)
        operands = matched_operands(decl.witness_inputs, call.args, call.explicit)
        return [arg for p, arg in operands if p.proof]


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

    def _children(self, term: list[Token], proof: bool) -> list[list[Token]]:
        head = term[0].value
        if head in {"let", "have"} and (binding := local_binding(term)):
            return [binding[-1]]
        if head == "by":
            return self._tactic(term)
        if head in {"if", "bif", "match"}:
            return [arm.result for arm in arms(term)]
        if value := self.sources.products.identity(term):
            return [value]
        return self.calls.uses(term, proof)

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
            pending.extend(self._children(term, proof))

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

    def _assumption(self, term: list[Token], data: set[Span]) -> Span | None:
        """Only one in-scope postponed proof can fill a bare `assumption`."""
        if len(term) not in {2, 4} or term[0].value != "by":
            return None
        if [t.value for t in term[1:]] not in (["assumption"], ["{", "assumption", "}"]):
            return None
        self.remaining -= len(self.n.tokens)
        if self.remaining < 0:
            return None
        index = self.index[term[0].start]
        return self._premise(index, data)

    def _premise(self, index: int, data: set[Span]) -> Span | None:
        scopes = Captures(self.n)
        match = None
        for binder, span in self.sources.sources.items():
            if span[1] > index or span in data:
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
                match = span
        return match

    def _target(self, term: list[Token], span: Span, proof: bool, data: set[Span]) -> Span | None:
        if proof and (target := self._assumption(term, data)):
            return target
        return self.sources.scalar(*span)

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
                result = self.sources.products.span(term)
                if term[0].value in {"by", "sorry", "admit"} and result not in data:
                    # The result of a closure is outside its call site. Give a
                    # postponed tactic there the same role as the returned value.
                    delayed.update((span, result))
                    sources.add(result)
                target = self._target(term, result, proof, data)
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
