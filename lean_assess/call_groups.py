"""Assign named and positional inputs within one application group."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Protocol

from .identifiers import canonical
from .input_links import as_value, linked
from .model import Span, Token
from .names import Arity, Declaration, Parameter, Parameters, Shape
from .resolution import Resolution
from .type_terms import group_indices, group_span, matching_pairs


class ElementBindings(Protocol):
    """Callable elements inferred at their particular lambda binders."""

    elements: dict[int, Declaration]

    def collection_elements(self, bindings: dict[int, Declaration]) -> None: ...


class ArgumentTarget(Protocol):
    """A consumer of resolved arguments and their positional order."""

    def argument(self, first: int, end: int, proof: bool, shape: Shape | None = None) -> None: ...
    def reorder(self, fields: list[Span]) -> None: ...


@dataclass
class Supplied:
    """A single application group. Lean fills named positions before positional ones."""

    ordinary: list[Span] = field(default_factory=list)
    named: dict[str, Span] = field(default_factory=dict)

    def _inferred(self, inputs: Parameters) -> set[int]:
        """A named argument can determine an earlier, otherwise unsupplied input.

        Lean looks up the first matching binder for each label. A type
        that uses a repeated name refers to its nearest prior binding.
        """
        if not self.named:
            return set()
        # Walk back through the types of inferred arguments too. For
        # (n : Nat) (i : Fin n) (valid : i = i), the elaborated equality
        # mentions Fin n. A named valid therefore supplies both i and n.
        first: dict[str, int] = {}
        for i, p in enumerate(inputs):
            first.setdefault(p.name, i)
        needed: set[int] = set()
        inferred: set[int] = set()
        for i in reversed(range(len(inputs))):
            p = inputs[i]
            if links := p.links:
                if links.slot in needed:
                    inferred.add(i)
                if i in inferred or (p.name in self.named and first[p.name] == i):
                    needed.update(links.domain)
        return inferred

    def _positions(
        self, inputs: Parameters, explicit: bool
    ) -> tuple[list[tuple[Parameter, Span]], Parameters]:
        supplied = []
        names = self.named.copy()
        remaining = []
        position = 0
        inputs = linked(inputs)
        inferred = self._inferred(inputs)
        for i, p in enumerate(inputs):
            if p.name in names:
                supplied.append((p, names.pop(p.name)))
            elif (explicit or not p.implicit) and position < len(self.ordinary):
                supplied.append((p, self.ordinary[position]))
                position += 1
            elif i not in inferred:
                remaining.append(p)
        return ([], ()) if names else (supplied, tuple(remaining))

    def residual(self, inputs: Parameters, explicit: bool) -> Parameters:
        """An ordinary partial application fills defaults before becoming a new value."""
        supplied, rest = self._positions(inputs, explicit)
        if not supplied or len(supplied) != len(self.ordinary) + len(self.named):
            return ()
        # Inferred and defaulted arguments do not occupy ordinary positions
        # in the new function. A named call needs known defaults to reorder it.
        if self.named and any(p.defaulted is None and not p.implicit for p in rest):
            return ()
        return rest if explicit else tuple(p for p in as_value(rest) if not p.implicit)

    def bind(self, inputs: Parameters, explicit: bool, target: ArgumentTarget) -> Parameters:
        supplied, rest = self._positions(inputs, explicit)
        if not supplied:
            return rest
        if self.named:
            target.reorder([span for _, span in supplied])
        for p, (a, b) in supplied:
            if p.proof is not None:
                target.argument(a, b, p.proof, p.shape)
        return rest


def _arguments(term: list[Token], pairs: dict[int, int], start: int, limit: int) -> Supplied | None:
    """Require an entire sequence of atoms. Reject infix terms and ambiguous groups."""
    args = Supplied()
    for i in group_indices(term, pairs, start, limit):
        end = pairs.get(i, i) + 1
        if end > i + 3 and term[i].value == "(" and term[i + 2].value == ":=":
            name = canonical(term[i + 1].value)
            if name == "_" or name in args.named:
                return None
            args.named[name] = i + 3, end - 1
        elif i in pairs or term[i].kind in {"ident", "number", "literal"}:
            args.ordinary.append((i, end))
        else:
            return None
    return args


@dataclass
class _Initializer:
    scope: Resolution
    term: list[Token]
    pairs: dict[int, int]

    def _head(self, i: int, end: int, explicit: bool, depth: int) -> tuple[Parameters, int]:
        """A grouped callee or the standard identity can itself yield a function."""
        if i >= end:
            return (), i
        if self.term[i].value == "(" and i in self.pairs:
            close = self.pairs[i]
            return self.value(i + 1, close, depth), close + 1
        if self.term[i].kind != "ident":
            return (), i
        name = canonical(self.term[i].value)
        if name in {"id", "_root_.id"} and self.scope.operation(name) == "id":
            first = i + 1 + int(explicit)
            if first >= end or (explicit and self.term[i + 1].value != "_"):
                return (), first
            after = self.pairs.get(first, first) + 1
            return self.value(first, after, depth), after
        return self.scope.call(name, {}), i + 1

    def value(self, start: int, end: int, depth: int = 0) -> Parameters:
        """Bound nested applications, independently of the text inside a supplied argument."""
        i, end = group_span(self.term, self.pairs, start, end)
        if i >= end or depth >= 32:
            return ()
        explicit = self.term[i].value == "@"
        inputs, start = self._head(i + int(explicit), end, explicit, depth + 1)
        if not inputs or start == end:
            return as_value(inputs, explicit)
        args = _arguments(self.term, self.pairs, start, end)
        return args.residual(inputs, explicit) if args else ()


def partial_inputs(scope: Resolution, rhs: list[Token]) -> Parameters:
    """Pair delimiters once for a module-level function such as `def sale := price 3`."""
    return _Initializer(scope, rhs, matching_pairs(rhs)).value(0, len(rhs))


def function_alias(decl: Declaration, inputs: Parameters) -> Declaration:
    if not inputs:
        return decl
    # A function value has no method receiver of its own. Its new
    # arity is the number of ordinary positions after filling defaults.
    shape = decl.arity
    if not any(p.defaulted for p in inputs):
        count = sum(not p.implicit for p in inputs)
        shape = Arity(count, count)
    return replace(decl, arity=shape, inputs=tuple(replace(p, receiver=False) for p in inputs))
