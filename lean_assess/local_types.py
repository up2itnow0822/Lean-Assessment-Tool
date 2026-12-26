"""Resolve explicitly shown goals against the bindings in scope at that position."""

from __future__ import annotations

from bisect import bisect_right
from contextlib import suppress
from dataclasses import replace
from functools import cached_property
from graphlib import CycleError, TopologicalSorter

from .case_values import constrained
from .collection_types import list_value
from .free_names import Captures
from .identifiers import KEYWORDS, canonical, first_component
from .local_terms import proof_head, proof_value
from .model import Token
from .names import Declaration, Exports
from .prop_types import PropNames
from .records import Projection
from .recursion import Helper
from .specialization import arity
from .stored_results import saved_element
from .syntax import FUN_ARROWS
from .term_opens import opened_span
from .type_ascriptions import ascribed_domain, shown_domain
from .type_terms import group_indices, group_span, is_predicate_type, matching_pairs, ungroup


class LocalTypes(Captures):
    """Look up written types and short type aliases without elaborating user code."""

    def __init__(self, projection: Projection, helpers: list[Helper] | None = None):
        super().__init__(projection)
        self.binders = projection.binders
        self.parameters: dict[int, Declaration] = {}
        self.arguments: dict[int, Exports] = {}
        self._separators = [h.separator for h in helpers] if helpers else []
        self._known: dict[int, Declaration] = {}
        self.elements: dict[int, Declaration] = {}
        self._headers = {h.first for h in helpers} if helpers else set()
        if helpers:
            self.binders = self.binders | dict.fromkeys(
                (h.name for h in helpers), Declaration(False)
            )
            self._prepare_helpers(helpers)

    def _prepare_helpers(self, helpers: list[Helper]) -> None:
        """A helper is visible everywhere, its parameters only within that helper."""
        pending = {}
        for h in helpers:
            scope = self.n.scope_at(h.separator)
            local = scope.helper_binders(h.head, self.n.binders)
            if h.head:
                self._helper_parameters(h, local)
            if h.typ:
                self.binders[h.name] = scope.typed_value(h.typ, local, h.head)
            elif self._word(h.separator) == ":=" and h.end - h.separator <= 97:
                pending[h.name] = h
        if pending:
            self._infer_helpers(pending)

    @cached_property
    def _caller_sites(self) -> dict[str, int | None]:
        """Unique identifiers in a short caller without binding syntax."""
        if self.n.result_end - self.n.body > 96:
            return {}
        sites: dict[str, int | None] = {}
        for i in range(self.n.body, self.n.result_end):
            t = self.t[i]
            if t.value in {"(", ")", "<", "$", ">", "#", "[", "]"}:
                continue
            if t.kind != "ident" or t.value in KEYWORDS:
                return {}
            key = canonical(t.value)
            sites[key] = None if key in sites else i
        return sites

    def _direct_call(self, h: Helper) -> list[Token]:
        """Match a complete positional application at the root or in parentheses."""
        if any(t.kind != "ident" for t in h.head):
            return []
        i = self._caller_sites.get(h.name)
        if i is None:
            return []
        last = i + 1 + len(h.head)
        if i == self.n.body:
            if last != self.n.result_end:
                return []
        elif self._word(i - 1) != "(" or self.n.pairs.get(i - 1) != last:
            return []
        args = self.t[i + 1 : last]
        return args if all(t.kind == "ident" for t in args) else []

    def _helper_parameters(self, h: Helper, local: Exports) -> None:
        # A bare helper parameter shadows its namesake. Only the caller's
        # actual argument can supply a missing receiver type.
        for formal, actual in zip(h.head, self._direct_call(h), strict=False):
            name = canonical(formal.value)
            source = self.binders.get(canonical(actual.value))
            if name in local and source and source.receiver_type and not source.arity:
                local[name] = replace(local[name], receiver_type=source.receiver_type)
                self.arguments.setdefault(h.separator, {})[name] = local[name]
        for token in self.t[h.separator + 1 : h.end]:
            if token.kind != "ident":
                continue
            name = first_component(canonical(token.value))
            if name in local and local[name] is not self.n.binders.get(name):
                self.parameters[token.start] = local[name]

    def _infer_helpers(self, pending: dict[str, Helper]) -> None:
        """Resolve short, acyclic aliases independently of their declaration order."""
        order: TopologicalSorter[str] = TopologicalSorter()
        for name, h in pending.items():
            reads = {
                canonical(t.value)
                for t in self.t[h.separator + 1 : h.end]
                if t.kind == "ident" and t.start not in self.parameters
            }
            order.add(name, *reads.intersection(pending))
        # A cycle leaves those results unknown. TopologicalSorter can
        # still return independent helpers and their callers.
        with suppress(CycleError):
            order.prepare()
        while order.is_active():
            ready = order.get_ready()
            for name in ready:
                h = pending[name]
                if self.returned_proof(h.separator + 1, h.end):
                    self.binders[name] = Declaration(False, witness=True, arity=arity(h.head, []))
            order.done(*ready)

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
            if name in needed and not self._pattern_head(i) and (limits := self._local(i)):
                first, end = limits
                starts.setdefault(max(first, i + 1), []).append((name, end, i))
            needed.add(first_component(name))
        return starts

    def _pattern_head(self, i: int) -> bool:
        """In `| some item =>`, only item binds a name for use in the branch."""
        return (
            i + 1 < len(self.t)
            and (self._word(i - 1) == "|" or self._word(i - 2) == "|" and self._word(i - 1) == ".")
            and self.t[i + 1].kind == "ident"
            and self._word(i + 1) not in KEYWORDS
        )

    @cached_property
    def uses(self) -> dict[int, int]:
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

    def _context(
        self, term: list[Token], known: dict[int, Declaration], before: int | None = None
    ) -> Exports:
        extra: Exports = {}
        for t in term:
            index = self.uses.get(t.start)
            if index is not None and index in known and (before is None or index < before):
                extra[first_component(canonical(t.value))] = known[index]
            elif bound := self.parameters.get(t.start):
                extra[first_component(canonical(t.value))] = bound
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
            return constrained(scope, local, rhs, scope.typed_value(typ, local))
        if literal := list_value(scope, term, local):
            return literal
        decl = scope.inferred(term, local)
        decl = saved_element(scope, local, term, decl)
        if proof_value(term, scope, local) or scope.proof_alias(term, local):
            return replace(decl, witness=True)
        if term and term[-1].value in {"Prop", "0"} and is_predicate_type(term):
            return replace(decl, predicate_domain=arity([], term))
        return decl

    def collection_elements(self, bindings: dict[int, Declaration]) -> None:
        """Revisit cached initializer types once after resolving the enclosing map."""
        self.elements.update(bindings)
        first = min(bindings)
        indices = (k for k in self._known if k >= first)
        for i in sorted(indices, key=lambda i: (self.initializers.get(i - 1, i), -i)):
            self._known[i] = self._value(i, self._known)

    def _value(self, i: int, known: dict[int, Declaration]) -> Declaration:
        if i in self.elements:
            return self.elements[i]
        if self._word(i - 1) in {"if", "match"} and self._word(i + 1) == ":":
            return Declaration(False, witness=True)
        scope = self.n.scope_at(i)
        if signature := self._binding_signature(i):
            head, typ, assign = signature
            if typ:
                local = scope.helper_binders(head, self._context(head + typ, known, i))
                return scope.typed_value(typ, local, head)
            end = self.initializers.get(i - 1, i)
            if assign + 1 < end <= assign + 97:
                rhs = self.t[assign + 1 : end]
                local = scope.helper_binders(head, self._context(head + rhs, known))
                value = self._inferred(i, rhs, local)
                if rhs[0].value in {"let", "have"} and self.returned_proof(assign + 1, end):
                    value = replace(value, witness=True)
                return self._as_function(value, head)
        elif typ := self._annotation(i):
            local = self._context(typ, known)
            return scope.typed_value(typ, local)
        return Declaration(False)

    @staticmethod
    def _as_function(value: Declaration, head: list[Token]) -> Declaration:
        """An alias can add arguments before the inputs of the returned function."""
        if not head:
            return value
        inputs = arity(head, [])
        if value.arity is not None:
            inputs = inputs.followed_by(value.arity)
        return replace(value, arity=inputs)

    @cached_property
    def _remaining(self) -> dict[int, list[int]]:
        # An alias in the caller can depend on a helper that has yet to be
        # classified. Order local values by the end of their initializer.
        # An inner declaration at a shared end is available to the outer one.
        groups: dict[int, list[int]] = {}
        indices = set(self.uses.values())
        for i in sorted(indices, key=lambda i: (self.initializers.get(i - 1, i), -i)):
            groups.setdefault(bisect_right(self._separators, i), []).append(i)
        return groups

    def context(self, domain: list[Token], *, before: int | None = None) -> Exports:
        # Sibling helpers are visible in one another's bodies. A signature
        # still sees the enclosing parameters bearing those names.
        if before in self._headers:
            return self.n.binders
        if self._remaining:
            for t in domain:
                i = self.uses.get(t.start)
                if i is not None and i not in self._known:
                    group = bisect_right(self._separators, i)
                    for index in self._remaining.pop(group, []):
                        self._known[index] = self._value(index, self._known)
        return self._context(domain, self._known, before)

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
