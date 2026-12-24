"""Shared receiver syntax for source argument and operation resolution."""

from __future__ import annotations

from collections.abc import Iterator

from .identifiers import canonical, first_component
from .lexer import CLOSE
from .local_scopes import LocalScopes
from .model import Token
from .names import Declaration, Exports
from .syntax import FUN_ARROWS, outer_indices
from .type_terms import ARROWS, arrow_domains


class Receivers(LocalScopes):
    def _ascribed(self, a: int, b: int) -> Declaration | None:
        """Allow a receiver whose type is explicit inside a complete group."""
        if b - a > 96:
            return None
        section = self.t[a:b]
        show = self._word(a) == "show"
        for k in outer_indices(section):
            word = section[k].value
            if word in FUN_ARROWS or word in {":=", ";", "let", "have", "fun", "λ", "by"}:
                break
            if word != ("from" if show else ":"):
                continue
            typ = section[1:k] if show else section[k + 1 :]
            if not typ or any(typ[i].value in ARROWS | {"×", "⊕"} for i in outer_indices(typ)):
                break
            props = self.n.scope_at(a)
            return props.binding(typ, self.n.binders)
        return None

    def grouped_receivers(self, start: int) -> Iterator[tuple[int, int, str, Declaration | None]]:
        """In (xs).head the method name and receiver are separate tokens."""
        for i, stop in self.n.pairs.items():
            if i < start or self._word(i) != "(" or self._word(stop + 1) != ".":
                continue
            if stop + 2 >= len(self.t) or self.t[stop + 2].kind != "ident":
                continue
            a, b = i + 1, stop
            while self.n.pairs.get(a) == b - 1 and self._word(a) == "(":
                a, b = a + 1, b - 1
            if a + 1 == b and self.t[a].kind == "ident":
                label = canonical(self._word(a) + "." + self._word(stop + 2))
                yield i, stop + 2, label, None
            elif receiver := self._ascribed(a, b):
                yield i, stop + 2, canonical(self._word(stop + 2)), receiver

    def _annotation(self, i: int) -> list[Token]:
        """Read the type of a let or binder, without crossing a delimiter."""
        j = i + 1
        while j < min(i + 96, len(self.t)) and self.t[j].kind == "ident":
            j += 1
        if self._word(j) != ":":
            return []
        first = j + 1
        j = first
        while j < len(self.t) and j - first <= 96:
            word = self._word(j)
            if word in CLOSE or word in FUN_ARROWS or word in {":=", "←", "<-", "|", ";"}:
                return self.t[first:j]
            j = self.n.pairs.get(j, j) + 1
        return []

    def _type(self, binder: int, i: int, input_type: list[Token]) -> Declaration:
        """A simple equation can bind the declared input without repeating a type."""
        if binder == self.n.body and self._word(binder) == "|" and self._word(i + 1) == "=>":
            typ = input_type
        else:
            typ = self._annotation(i)
        if not typ or arrow_domains(typ):
            return Declaration(False)
        return self.n.scope_at(i).binding(typ, self.n.binders)

    def _bindings(
        self, names: set[str], typ: list[Token]
    ) -> dict[int, list[tuple[str, int, Declaration]]]:
        starts: dict[int, list[tuple[str, int, Declaration]]] = {}
        domains = arrow_domains(typ)
        for i in range(self.n.body, len(self.t)):
            name = canonical(self._word(i))
            if name not in names or (binder := self._binding_at(self.n.body, i)) is None:
                continue
            first, stop = self.shadow(binder, i, len(self.t))
            if first < stop:
                receiver = self._type(binder, i, domains[0] if domains else [])
                starts.setdefault(first, []).append((name, stop, receiver))
        return starts

    def contexts(
        self, uses: dict[int, str], typ: list[Token]
    ) -> Iterator[tuple[int, str, Exports]]:
        """Take the receiver in scope here, including a different type under a shadow."""
        names = {first_component(name) for name in uses.values()}
        starts = self._bindings(names, typ)
        active: dict[str, list[tuple[int, Declaration]]] = {}
        for i in range(self.n.body, len(self.t)):
            for name, end, receiver in starts.pop(i, ()):
                active.setdefault(name, []).append((end, receiver))
            if i not in uses:
                continue
            name = uses[i]
            key = first_component(name)
            stack = active.get(key)
            while stack and stack[-1][0] <= i:
                stack.pop()
            yield i, name, {key: stack[-1][1]} if stack else self.n.binders

    def resolve(self, uses: dict[int, str], typ: list[Token]) -> Iterator[tuple[int, str]]:
        for i, name, local in self.contexts(uses, typ):
            # A separated projection on an unknown receiver (e.g. xs[i].get!)
            # is independent of a local helper also named get!.
            if first_component(name) == name:
                yield i, name
            else:
                yield i, self.n.scope_at(i).operation(name, local)
