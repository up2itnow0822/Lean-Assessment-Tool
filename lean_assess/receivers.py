"""Shared receiver syntax for source argument and operation resolution."""

from __future__ import annotations

from collections.abc import Iterator

from .applications import BOUNDARY
from .case_values import subject
from .collection_stages import Stages, step
from .completed_calls import pipe_start
from .identifiers import canonical, first_component
from .local_scopes import LocalScopes
from .model import Token
from .names import Declaration, Exports
from .pattern_fields import matched_fields
from .receiver_values import grouped_owner, inferred_member, inferred_members, piped_owner
from .records import Projection
from .selected_receivers import selected_receivers
from .sequence_literals import prefix
from .syntax import FUN_ARROWS, outer_indices
from .type_terms import ARROWS, arrow_domains, group_span
from .value_scope import literal_receiver, literal_type


def _tactic_ascription(section: list[Token]) -> int:
    """A final `: Name` belongs to the group, even after named tactics.

    Do not pick an earlier annotation on a local binding, or jump
    across a comma to another component of a tuple.
    """
    if (
        len(section) >= 5
        and section[-2].value == ":"
        and section[-1].kind == "ident"
        and not any(section[k].value == "," for k in outer_indices(section, 1))
    ):
        return len(section) - 2
    return 1


class Receivers(LocalScopes):
    def __init__(self, projection: Projection):
        super().__init__(projection)
        self.receiver_sites: dict[int, Token] = {}
        self.stages = Stages(projection, self.openers)
        self.fields: dict[int, tuple[int, Declaration]] = {}

    def _ascribed(self, a: int, b: int) -> Declaration | None:
        """Allow a receiver whose type is explicit inside a complete group."""
        if b - a > 96:
            return None
        section = self.t[a:b]
        show = self._word(a) == "show"
        # An initial tactic can itself be ascribed a type, as in
        # (by exact start : Counter).read. Nested tactics need their own scope.
        first = _tactic_ascription(section) if self._word(a) == "by" else 0
        for k in outer_indices(section, first):
            word = section[k].value
            if word in FUN_ARROWS or word in {":=", ";", ",", "let", "have", "fun", "λ", "by"}:
                break
            if word != ("from" if show else ":"):
                continue
            typ = section[1:k] if show else section[k + 1 :]
            if not typ or any(typ[i].value in ARROWS | {"×", "⊕"} for i in outer_indices(typ)):
                break
            props = self.n.scope_at(a)
            return props.typed_value(typ, self.n.visible_types(typ, a))
        return None

    def _indexing(self, i: int, start: int) -> bool:
        if i <= start or self.t[i - 1].end != self.t[i].start:
            return False
        prev = self.t[i - 1]
        return prev.kind in {"ident", "number", "literal"} or prev.value in {")", "]", "⟩"}

    def _pipe_head(self, start: int, i: int) -> bool:
        """In 'f xs |>.m', the receiver is the result of f, not xs."""
        if i > start and self._word(i - 1) not in BOUNDARY:
            return False
        return not self.n.scope_at(i).notation.defines("|")

    def _named(self, site: int, member: int) -> tuple[str, Declaration | None]:
        """Read the owner at its own source position, before the pipe or dot."""
        self.receiver_sites[member] = self.t[site]
        field = canonical(self.t[member].value)
        if first_component(field) in {"fst", "snd"}:
            term = [self.t[site]]
            owner = subject(self.n.scope_at(site), self.n.visible_types(term, site), term)
            if owner.components and not (owner.arity and owner.arity.required):
                return field, owner
        label = canonical(self.t[site].value + "." + self.t[member].value)
        if site >= self.n.body and (known := inferred_member(self.n, site, label)):
            return known
        return label, None

    def _piped_call(self, start: int, pipe: int) -> Declaration | None:
        owner = self.n.receiver_bindings.get(self.t[pipe + 1].start)
        if owner or pipe < self.n.body:
            return owner
        first = pipe_start(self.t, self.openers, start, pipe)
        if (
            first + 1 >= pipe
            or self.n.pairs.get(first) == pipe - 1
            or not self._pipe_head(start, first)
        ):
            return None
        return piped_owner(self.n, first, pipe)

    def _direct_pipe(self, start: int, i: int) -> tuple[int, str, Declaration | None] | None:
        """Retain the binding of a name, including one wrapped by id."""
        left = self.openers.get(i, i) - 1
        if (
            left >= start
            and self._word(left) in {"id", "_root_.id"}
            and self._pipe_head(start, left)
        ):
            owner = self.n.receiver_bindings.get(self.t[left].start) or grouped_owner(
                self.n, left, i + 1
            )
            if owner:
                return left, canonical(self._word(i + 3)), owner
            return None
        if self.t[i].kind == "ident" and self._pipe_head(start, i):
            label, binding = self._named(i, i + 3)
            return i, label, binding
        return None

    def _piped_names(self, start: int) -> Iterator[tuple[int, int, str, Declaration | None]]:
        for i in range(start, len(self.t) - 3):
            if self._word(i + 1) != "|>":
                continue
            carried = self.stages.advance(start, i + 1) if i >= self.n.body else None
            if self._word(i + 2) != "." or self.t[i + 3].kind != "ident":
                continue
            if owner := carried or self._piped_call(start, i + 1):
                # Start at the dot. The call before the pipe must still
                # have its own proof and value arguments assessed.
                yield i + 2, i + 3, canonical(self._word(i + 3)), owner
            elif short := self._direct_pipe(start, i):
                left, label, binding = short
                yield left, i + 3, label, binding

    def _dot(self, start: int, left: int, stop: int) -> int | None:
        dot = stop + 1
        if self._word(dot) == "|>":
            if not self._pipe_head(start, left):
                return None
            dot += 1
        if dot + 1 < len(self.t) and self._word(dot) == "." and self.t[dot + 1].kind == "ident":
            return dot
        return None

    def _literals(self, start: int) -> Iterator[tuple[int, int, str, Declaration]]:
        """Distinguish a list like [x].head from an indexed item like rows[x].head."""
        for i, stop in self.n.pairs.items():
            if i < start or self._word(i) != "[":
                continue
            marker = prefix(self.t, i) if i > start else ""
            left = i - int(bool(marker))
            if left == i and self._indexing(i, start):
                continue
            if (dot := self._dot(start, left, stop)) is None:
                continue
            if owner := literal_type(self.n.scope_at(i), marker):
                yield left, dot + 1, canonical(self._word(dot + 1)), owner

    def _mapped(self, known: dict[int, Declaration], first: int, end: int) -> Declaration | None:
        """Each group closes after its own receiver. Read only the new method.

        A long series of grouped maps can exceed the limit on one expression
        while each step is small. No step may borrow a neighbouring binding.
        """
        base = known.get(first)
        if not base or not base.components:
            return None
        dot = self.n.pairs[first] + 1
        if not 2 <= end - dot <= 96 or self._word(dot) != ".":
            return None
        return step(self.n, base, dot + 1, end)

    def _group_owner(
        self, known: dict[int, Declaration], i: int, a: int, b: int
    ) -> Declaration | None:
        owner = self.n.receiver_bindings.get(self.t[i].start)
        if not owner:
            owner = self._mapped(known, a, b) or grouped_owner(self.n, a, b)
        if owner and owner.components:
            known[i] = owner
        return owner

    def grouped_receivers(self, start: int) -> Iterator[tuple[int, int, str, Declaration | None]]:
        """In (xs).head the method name and receiver are separate tokens."""
        yield from inferred_members(self.n, start)
        yield from self._piped_names(start)
        yield from self._literals(start)
        yield from selected_receivers(self.n, self.openers, start)
        known: dict[int, Declaration] = {}
        for i, stop in self.n.pairs.items():
            if i < start or self._word(i) != "(" or (dot := self._dot(start, i, stop)) is None:
                continue
            a, b = group_span(self.t, self.n.pairs, i + 1, stop)
            if owner := self._group_owner(known, i, a, b):
                yield i, dot + 1, canonical(self._word(dot + 1)), owner
            elif a + 1 == b and self.t[a].kind == "ident":
                yield i, dot + 1, *self._named(a, dot + 1)
            elif receiver := self._ascribed(a, b):
                yield i, dot + 1, canonical(self._word(dot + 1)), receiver

    def _type(self, binder: int, i: int, input_type: list[Token]) -> Declaration:
        """Use the type of the specific input in an equation or direct match."""
        if i in self.fields and self.fields[i][0] == binder:
            return self.fields[i][1]
        if i == binder + 1 and self._word(i + 1) == ":=":
            end = self.initializers.get(binder, i)
            if i + 2 < end <= i + 98 and (
                value := literal_receiver(self.n.scope_at(i), self.t[i + 2 : end])
            ):
                return value
        typ = self._annotation(i)
        if not typ or arrow_domains(typ):
            return Declaration(False)
        return self.n.scope_at(i).binding(typ, self.n.binders)

    def _bindings(
        self, names: set[str], typ: list[Token]
    ) -> dict[int, list[tuple[str, int, Declaration]]]:
        starts: dict[int, list[tuple[str, int, Declaration]]] = {}
        domains = arrow_domains(typ)
        self.fields = matched_fields(self.n, typ)
        for i in range(self.n.body, len(self.t)):
            name = canonical(self._word(i))
            if name not in names or (binder := self._binding_at(self.n.body, i)) is None:
                continue
            if self._word(i - 1) == "(" and self._word(i + 1) == ":=":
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
            site = self.receiver_sites.get(i, self.t[i])
            owner = stack[-1][1] if stack else self.n.helper_parameter(site)
            if stack and owner and not owner.receiver_type:
                owner = self.n.receiver_bindings.get(site.start, owner)
            yield i, name, {key: owner} if owner else self.n.binders

    def resolve(self, uses: dict[int, str], typ: list[Token]) -> Iterator[tuple[int, str]]:
        for i, name, local in self.contexts(uses, typ):
            # A separated projection on an unknown receiver (e.g. xs[i].get!)
            # is independent of a local helper also named get!.
            if first_component(name) == name:
                yield i, name
            else:
                yield i, self.n.scope_at(i).operation(name, local)
