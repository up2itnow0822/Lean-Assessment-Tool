"""Resolve explicitly shown goals against the bindings in scope at that position."""

from __future__ import annotations

from functools import cached_property

from .free_names import Captures
from .identifiers import KEYWORDS, canonical, first_component
from .model import Token
from .names import Declaration, Exports
from .syntax import LOCAL_BINDINGS
from .type_terms import ungroup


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

    def _value(self, i: int, known: dict[int, Declaration]) -> Declaration:
        scope = self.n.scope_at(i)
        if typ := self._annotation(i):
            return scope.binding(typ, self._context(typ, known))
        if self._word(i - 1) in LOCAL_BINDINGS and self._word(i + 1) == ":=":
            end = self.initializers.get(i - 1, i)
            if i + 2 < end <= i + 98:
                rhs = self.t[i + 2 : end]
                return scope.inferred(rhs, self._context(rhs, known))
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

    def role(self, i: int, domain: list[Token]) -> bool | None:
        local = self.context(domain)
        result = self.n.scope_at(i).role(domain, local)
        if result is None:
            term = ungroup(domain)
            if len(term) == 1 and canonical(term[0].value) in local:
                return False
        return result
