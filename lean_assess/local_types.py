"""Resolve explicitly shown goals against the bindings in scope at that position."""

from __future__ import annotations

from dataclasses import replace
from functools import cached_property

from .free_names import Captures
from .identifiers import KEYWORDS, canonical, first_component
from .local_terms import proof_head, proof_value
from .model import Token
from .names import Declaration, Exports
from .show_terms import ascribed_domain, shown_domain
from .specialization import arity
from .type_terms import group_indices, is_predicate_type, matching_pairs, ungroup


class LocalTypes(Captures):
    """Look up written types and short type aliases without elaborating user code."""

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
        return self.n.binders | extra if extra else self.n.binders

    def _wrapper(self, i: int, term: list[Token], local: Exports) -> int:
        """Only standard identity applications can forward their argument's role."""
        name = canonical(term[0].value)
        if first_component(name) in local:
            return 0
        scope = self.n.scope_at(i)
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
        term = ungroup(rhs)
        while term and (start := self._wrapper(i, term, local)):
            if matching_pairs(term).get(start, start) != len(term) - 1:
                break
            rhs = term[start:]
            term = ungroup(rhs)
        if typ := ascribed_domain(rhs) or shown_domain(term):
            return scope.binding(typ, local)
        decl = scope.inferred(term, local)
        if term and term[-1].value in {"Prop", "0"} and is_predicate_type(term):
            return replace(decl, predicate_domain=arity([], term))
        return decl

    def _value(self, i: int, known: dict[int, Declaration]) -> Declaration:
        scope = self.n.scope_at(i)
        if signature := self._binding_signature(i):
            head, typ, assign = signature
            if typ:
                local = self._context(typ, known)
                decl = scope.binding(typ, local, head)
                if scope.proposition(typ, local):
                    decl = replace(decl, witness=True)
                return replace(decl, arity=arity(head, typ)) if head else decl
            end = self.initializers.get(i - 1, i)
            if assign + 1 < end <= assign + 97:
                rhs = self.t[assign + 1 : end]
                local = self._context(rhs, known)
                value = self._inferred(i, rhs, local)
                if proof_value(rhs, scope, local) or scope.proof_alias(rhs, local):
                    value = replace(value, witness=True)
                if not head:
                    return value
                inputs = arity(head, [])
                if value.arity is not None:
                    inputs = inputs.followed_by(value.arity)
                return replace(value, arity=inputs)
        elif typ := self._annotation(i):
            local = self._context(typ, known)
            return replace(scope.binding(typ, local), witness=scope.proposition(typ, local))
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
