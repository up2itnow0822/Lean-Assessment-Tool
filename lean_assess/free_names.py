"""Find references to section variables in a declaration's written body."""

from __future__ import annotations

from collections.abc import Collection, Iterator

from .domain_names import label, local_indices
from .identifiers import canonical, first_component
from .local_scopes import BINDERS, BINDING_END, LocalScopes, Shadows
from .recursion import RecursiveGroups
from .recursive_layout import Scope
from .syntax import QUANTIFIERS


class Captures(LocalScopes):
    """Only occurrences with no intervening local binder can capture an outer name."""

    def _pattern(self, i: int) -> bool:
        """A vertical bar also starts the fallback of a failed do binding."""
        j = i + 1
        while j < min(len(self.t), i + 97):
            word = self._word(j)
            if word == "=>":
                # A known constructor in a pattern introduces no local name.
                atom = self._word(i)
                if atom in {"true", "false"}:
                    return self.n.scope_at(i).operation(atom, self.n.binders) != "Bool." + atom
                return True
            if word in {
                "|",
                ";",
                ":=",
                "←",
                "<-",
                "return",
                "let",
                "by",
                "do",
                "fun",
                "λ",
                "if",
                "unless",
            }:
                break
            j = self.n.pairs.get(j, j) + 1
        return False

    def _named_pattern(self, i: int) -> int | None:
        """Only a pattern can bind a name in `(field := value)`."""
        named = False
        for j in self._preceding(self.n.body, i):
            word = self._word(j)
            if word == ":=" and self._word(j - 2) == "(" and self.n.pairs.get(j - 2, 0) > i:
                named = True
            elif word in BINDING_END or word in BINDERS or word == "with":
                return j if named and word == "|" else None
        return None

    def _parameter(self, start: int, i: int) -> bool:
        # In 'let v : Vector Nat offset := ...' the last word is a
        # reference. A local function can also have typed parameters.
        if self._word(start - 1) in {".", "`"}:
            return False
        quantified = self._word(start) in QUANTIFIERS
        legacy = self._word(start) == "λ"
        j = start + 1
        while j < i:
            if legacy and self._word(j) == ",":
                return False
            if self._word(j) in {":", "then", "else", "do", "return"} or (
                quantified and self._word(j) in {",", "∈", "∉", "⊆", "<", "≤"}
            ):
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
        if start is None:
            start = self._named_pattern(i)
        if start is None or not self._parameter(start, i):
            return None
        if self._word(start) == "|" and not self._pattern(i):
            return None
        if self._word(start) in QUANTIFIERS:
            return self._quantified(start, i)
        return self.shadow(start, i, len(self.t))

    def collect(self, names: Collection[str], bindings: RecursiveGroups) -> set[str]:
        return {name for _, name in self.free(names, bindings, first_only=True)}

    def _eligible(self, i: int, local: set[int], positions: Collection[int] | None) -> bool:
        return (
            self.t[i].kind == "ident" and i not in local and (positions is None or i in positions)
        )

    def free(
        self,
        names: Collection[str],
        bindings: RecursiveGroups,
        *,
        first_only: bool = False,
        positions: Collection[int] | None = None,
    ) -> Iterator[tuple[int, str]]:
        """Report uses outside of local scopes. A binder never counts as a use."""
        found: set[str] = set()
        local = local_indices(self.t, self.n.pairs, self.n.body, self.n.type_scopes)
        shadowed = Shadows()
        helpers = bindings.where_names
        for i in range(self.n.body, len(self.t)):
            token = self.t[i]
            shadowed.advance(i)
            bindings.nested_parameters(i, names, shadowed.active)
            if not self._eligible(i, local, positions):
                continue
            spelling = canonical(token.value)
            name = first_component(spelling)
            if name in found or name not in names or name in helpers or label(self.t, i):
                continue
            if name == spelling and (bounds := self._local(i)):
                shadowed.record(name, i, *bounds)
            elif i >= shadowed.active.get(name, 0):
                yield i, name
                if first_only:
                    found.add(name)
