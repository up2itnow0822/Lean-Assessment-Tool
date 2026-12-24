"""Find references to section variables in a declaration's written body."""

from __future__ import annotations

from collections.abc import Collection

from .domain_names import label, local_indices
from .identifiers import canonical, first_component
from .local_scopes import LocalScopes, Shadows
from .recursion import RecursiveGroups
from .recursive_layout import Scope


class Captures(LocalScopes):
    """Only occurrences with no intervening local binder can capture an outer name."""

    def _parameter(self, start: int, i: int) -> bool:
        # In 'let v : Vector Nat offset := ...' the last word is a
        # reference. A local function can also have typed parameters.
        j = start + 1
        while j < i:
            if self._word(j) == ":" or (self._word(j) == "," and self._word(start) in {"∀", "∃"}):
                return False
            close = self.n.pairs.get(j, j)
            j = (close if close < i else j) + 1
        return True

    def _quantified(self, start: int, i: int) -> tuple[int, int]:
        """A quantifier binds after its comma, only within the proposition."""
        j, end = start + 1, len(self.t)
        comma = None
        scope = Scope(self._indent(start) + 1)
        while j < end:
            self.remaining -= 1
            if self.remaining < 0 or self._word(j) == ":=":
                break
            if comma is not None and scope.ended(self.t[j], self._word(j - 1)):
                break
            if self._word(j) == ",":
                comma = j
            j = self.n.pairs.get(j, j) + 1
        return (comma + 1 if comma is not None else i), j

    def _hypothesis(self, i: int) -> tuple[int, int]:
        """In 'if h : p then … else …', h is still free in p."""
        delimiter = "then" if self._word(i - 1) == "if" else "with"
        end = len(self.t)
        first = i + 2
        while first < end and self._word(first) != delimiter:
            self.remaining -= 1
            if self.remaining < 0:
                return i, i
            first = self.n.pairs.get(first, first) + 1
        scope = Scope(self._indent(i - 1) + 1)
        return first + 1, self._scope_end(i - 1, i, end, scope)

    def _local(self, i: int) -> tuple[int, int] | None:
        if self._word(i - 1) in {"if", "match"} and self._word(i + 1) == ":":
            return self._hypothesis(i)
        start = self._binding_at(self.n.body, i)
        if start is None or not self._parameter(start, i):
            return None
        if self._word(start) in {"∀", "∃"}:
            return self._quantified(start, i)
        return self.shadow(start, i, len(self.t))

    def collect(self, names: Collection[str], bindings: RecursiveGroups) -> set[str]:
        found: set[str] = set()
        local = local_indices(self.t, self.n.pairs, self.n.body)
        shadowed = Shadows()
        helpers = (
            bindings.local_names.get(bindings.where, set()) if bindings.where is not None else set()
        )
        for i in range(self.n.body, len(self.t)):
            token = self.t[i]
            shadowed.advance(i)
            bindings.nested_parameters(i, names, shadowed.active)
            if token.kind != "ident" or i in local:
                continue
            name = first_component(canonical(token.value))
            if name in found or name not in names or name in helpers or label(self.t, i):
                continue
            if bounds := self._local(i):
                shadowed.record(name, i, *bounds)
            elif i >= shadowed.active.get(name, 0):
                found.add(name)
        return found
