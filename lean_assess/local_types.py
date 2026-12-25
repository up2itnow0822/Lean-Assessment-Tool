"""Resolve explicitly shown goals against the bindings in scope at that position."""

from __future__ import annotations

from dataclasses import replace
from functools import cached_property

from .free_names import Captures
from .identifiers import KEYWORDS, canonical, first_component
from .local_terms import proof_head, proof_value
from .model import Token
from .names import Declaration, Exports
from .prop_types import PropNames
from .records import Projection
from .show_terms import ascribed_domain, shown_domain
from .specialization import arity
from .syntax import FUN_ARROWS
from .term_opens import opened_span
from .type_terms import group_indices, group_span, is_predicate_type, matching_pairs, ungroup


class LocalTypes(Captures):
    """Look up written types and short type aliases without elaborating user code."""

    def __init__(self, projection: Projection, helpers: set[str] | None = None):
        super().__init__(projection)
        self.binders = projection.binders
        if helpers:
            # A trailing where declaration is visible from the beginning
            # of the body. Its arguments belong to the helper's own type.
            self.binders = self.binders | dict.fromkeys(helpers, Declaration(False))

    def _starts(self) -> dict[int, list[tuple[str, int, int]]]:
        # Visit binders backwards so adjacent declarations can share their
        # enclosing boundary. Resolve names forwards, after the initializer.
        starts: dict[int, list[tuple[str, int, int]]] = {}
        needed: set[str] = set()
        for i in range(len(self.t) - 1, self.n.body - 1, -1):
            token = self.t[i]
            if token.kind != "ident" or token.value in KEYWORDS:
                continue
            name = canonical(token.value)
            if name in needed and (limits := self._local(i)):
                first, end = limits
                starts.setdefault(max(first, i + 1), []).append((name, end, i))
            needed.add(first_component(name))
        return starts

    @cached_property
    def _uses(self) -> dict[int, int]:
        starts = self._starts()
        if not starts:
            return {}
        active: dict[str, list[tuple[int, int]]] = {}
        result = {}
        for i in range(self.n.body, len(self.t)):
            for name, end, index in reversed(starts.get(i, [])):
                active.setdefault(name, []).append((end, index))
            if self.t[i].kind != "ident":
                continue
            stack = active.get(first_component(canonical(self._word(i))))
            while stack and i >= stack[-1][0]:
                stack.pop()
            if stack:
                result[self.t[i].start] = stack[-1][1]
        return result

    def _context(self, term: list[Token], known: dict[int, Declaration]) -> Exports:
        extra: Exports = {}
        for t in term:
            index = self._uses.get(t.start)
            if index is not None and index in known:
                extra[first_component(canonical(t.value))] = known[index]
        return self.binders | extra if extra else self.binders

    @staticmethod
    def _wrapper(scope: PropNames, term: list[Token], local: Exports) -> int:
        """Only standard identity applications can forward their argument's role."""
        name = canonical(term[0].value)
        if first_component(name) in local:
            return 0
        if name in {"id", "_root_.id"} and scope.operation(name, local) == "id":
            return 1
        if (
            name in {"Id.run", "_root_.Id.run"}
            and scope.nominal(name) in {"Id.run", "_root_.Id.run"}
            and [t.value for t in term[1:3]] == ["do", "return"]
        ):
            return 3
        return 0

    def _inferred(self, i: int, rhs: list[Token], local: Exports) -> Declaration:
        scope = self.n.scope_at(i)
        # Initializers are bounded by _value. Each step consumes a wrapper,
        # leaving a single complete argument and its written type intact.
        scope, rhs = scope.opened_value(rhs)
        term = ungroup(rhs)
        while term and (start := self._wrapper(scope, term, local)):
            if matching_pairs(term).get(start, start) != len(term) - 1:
                break
            scope, rhs = scope.opened_value(term[start:])
            term = ungroup(rhs)
        if typ := ascribed_domain(rhs) or shown_domain(term):
            return scope.typed_value(typ, local)
        decl = scope.inferred(term, local)
        if proof_value(term, scope, local) or scope.proof_alias(term, local):
            return replace(decl, witness=True)
        if term and term[-1].value in {"Prop", "0"} and is_predicate_type(term):
            return replace(decl, predicate_domain=arity([], term))
        return decl

    def _value(self, i: int, known: dict[int, Declaration]) -> Declaration:
        scope = self.n.scope_at(i)
        if signature := self._binding_signature(i):
            head, typ, assign = signature
            if typ:
                local = self._context(typ, known)
                return scope.typed_value(typ, local, head)
            end = self.initializers.get(i - 1, i)
            if assign + 1 < end <= assign + 97:
                rhs = self.t[assign + 1 : end]
                local = self._context(rhs, known)
                value = self._inferred(i, rhs, local)
                if not head:
                    return value
                inputs = arity(head, [])
                if value.arity is not None:
                    inputs = inputs.followed_by(value.arity)
                return replace(value, arity=inputs)
        elif typ := self._annotation(i):
            local = self._context(typ, known)
            return scope.typed_value(typ, local)
        return Declaration(False)

    @cached_property
    def _values(self) -> dict[int, Declaration]:
        # A long chain of aliases costs one bounded pass, with no recursion.
        known: dict[int, Declaration] = {}
        for i in sorted(set(self._uses.values())):
            known[i] = self._value(i, known)
        return known

    def context(self, domain: list[Token]) -> Exports:
        return self._context(domain, self._values)

    def proof_reference(self, first: int, term: list[Token], *, head_only: bool = False) -> bool:
        """An ordinary name can be a definition, parameter, or nearer local value."""
        index = proof_head(term)
        if index is None:
            index = 0
            while index < len(term) and term[index].value in {"(", "@"}:
                index += 1
            if index == len(term) or term[index].kind != "ident" or term[index].value in KEYWORDS:
                return False
        scope = self.n.scope_at(first + index)
        local = self.context([term[index]])
        if head_only:
            return scope.proof_alias([term[index]], local)
        return proof_value(term, scope, local) or scope.proof_alias(term, local)

    def evidence_head(self, first: int, rhs: list[Token]) -> bool:
        """Only examine a full initializer if it can begin a proof result."""
        head = next((t.value for t in rhs if t.value != "("), "")
        if head in {
            "show",
            "open",
            "if",
            "bif",
            "match",
            "fun",
            "λ",
            "by",
            "let",
            "have",
            "id",
            "_root_.id",
        }:
            return True
        return self.proof_reference(first, rhs, head_only=True)

    def _results(self, start: int, end: int) -> list[tuple[int, int]]:
        """Only the continuation of a binding determines the sort of the result."""
        word = self._word(start)
        if word in {"let", "have"}:
            stop = self._after_initializer(start, start, end)
            if start < stop < end:
                return [(stop + int(self._word(stop) == ";"), end)]
        elif word in {"fun", "λ"}:
            for i in group_indices(self.t, self.n.pairs, start + 1, end):
                if self._word(i) in FUN_ARROWS:
                    return [(i + 1, end)]
        elif word == "by" and self._word(start + 1) == "exact":
            return [(start + 2, end)]
        elif word in {"if", "bif", "match"}:
            return self._alternatives(start, end)
        elif canonical(word) in {"id", "_root_.id"}:
            local = self.context([self.t[start]])
            if self.n.pairs.get(start + 1, start + 1) == end - 1 and self._wrapper(
                self.n.scope_at(start), self.t[start:end], local
            ):
                return [(start + 1, end)]
        return []

    def _alternatives(self, start: int, end: int) -> list[tuple[int, int]]:
        indices = group_indices(self.t, self.n.pairs, start + 1, end)
        if self._word(start) == "match":
            return self._cases(indices, end)
        parts = [i for i in indices if self._word(i) in {"if", "bif", "then", "else"}]
        if [self._word(i) for i in parts] == ["then", "else"]:
            left, right = parts
            return [(left + 1, right), (right + 1, end)]
        return []

    def _cases(self, indices: list[int], end: int) -> list[tuple[int, int]]:
        """Recognize complete, flat match alternatives with a body for every pattern."""
        markers = [i for i in indices if self._word(i) in {"match", "with", "|"} | FUN_ARROWS]
        if len(markers) < 3 or self._word(markers[0]) != "with" or len(markers) % 2 == 0:
            return []
        if any(self._word(i) != "|" for i in markers[1::2]):
            return []
        if any(self._word(i) not in FUN_ARROWS for i in markers[2::2]):
            return []
        return [(i + 1, j) for i, j in zip(markers[2::2], markers[3::2] + [end], strict=True)]

    def returned_proof(self, first: int, end: int) -> bool:
        """Follow short result paths under their original lexical bindings.

        Each step consumes a prefix or divides into disjoint branches. Never
        transfer a role from a condition, argument or other operand alone.
        """
        if end - first > 96:
            return False
        pending = [(first, end)]
        while pending:
            start, stop = opened_span(self.n, *pending.pop())
            term = self.t[start:stop]
            typ = ascribed_domain(term) or shown_domain(ungroup(term))
            if typ:
                if self.role(start, typ) is not True:
                    return False
                continue
            start, stop = group_span(self.t, self.n.pairs, start, stop)
            if start >= stop:
                return False
            if parts := self._results(start, stop):
                pending.extend(parts)
            elif not self.proof_reference(start, self.t[start:stop]):
                return False
        return True

    @staticmethod
    def _data_result(term: list[Token], decl: Declaration) -> bool:
        """A local type family can supply the goal of a data tactic."""
        if len(term) == 1 or decl.receiver_type.removeprefix("_root_.") == "Type":
            return True
        if not decl.arity or decl.predicate or decl.parameter or len(term) > 96:
            return False
        groups = matching_pairs(term)
        args = group_indices(term, groups, 1, len(term))
        return decl.arity.accepts(len(args)) and all(
            i in groups or term[i].kind in {"ident", "number", "literal"} for i in args
        )

    def role(self, i: int, domain: list[Token]) -> bool | None:
        local = self.context(domain)
        scope, domain = self.n.scope_at(i).opened_value(domain)
        result = scope.role(domain, local)
        if result is None and (term := ungroup(domain)) and term[0].kind == "ident":
            name = canonical(term[0].value)
            decl = local.get(name)
            if decl is None and first_component(name) not in local:
                decl = scope.data_family(name)
            if decl and self._data_result(term, decl):
                return False
        return result
