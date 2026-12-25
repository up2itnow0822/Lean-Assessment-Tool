"""Assign named and positional inputs within one application group."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Protocol

from .identifiers import canonical
from .model import Span, Token
from .names import Parameter, Parameters, as_value
from .resolution import Resolution
from .type_terms import group_indices, matching_pairs, ungroup


class ArgumentTarget(Protocol):
    """A consumer of resolved arguments and their positional order."""

    def argument(self, first: int, end: int, proof: bool) -> None: ...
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
        labels = set(self.named)
        earlier: dict[str, int] = {}
        inferred: set[int] = set()
        for i, p in enumerate(inputs):
            if p.name in labels:
                labels.remove(p.name)
                inferred.update(earlier[k] for k in p.depends_on if k in earlier)
            earlier[p.name] = i
        return inferred

    def _positions(
        self, inputs: Parameters, explicit: bool
    ) -> tuple[list[tuple[Parameter, Span]], Parameters]:
        supplied = []
        names = self.named.copy()
        remaining = []
        position = 0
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
                target.argument(a, b, p.proof)
        return rest


def _arguments(term: list[Token], start: int, pairs: dict[int, int]) -> Supplied | None:
    """Require an entire sequence of atoms. Reject infix terms and ambiguous groups."""
    args = Supplied()
    for i in group_indices(term, pairs, start, len(term)):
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


def _head(
    scope: Resolution, term: list[Token], pairs: dict[int, int], explicit: bool
) -> tuple[Parameters, int]:
    """A grouped callee or the standard identity can itself yield a function."""
    i = int(explicit)
    if i >= len(term):
        return (), i
    if term[i].value == "(" and i in pairs:
        return _value(scope, term[i + 1 : pairs[i]]), pairs[i] + 1
    if term[i].kind != "ident":
        return (), i
    name = canonical(term[i].value)
    if name in {"id", "_root_.id"} and scope.operation(name) == "id":
        first = i + 1 + int(explicit)
        if first >= len(term) or (explicit and term[i + 1].value != "_"):
            return (), first
        after = pairs.get(first, first) + 1
        return _value(scope, term[first:after]), after
    return scope.call(name, {}), i + 1


def _value(scope: Resolution, term: list[Token]) -> Parameters:
    term = ungroup(term)
    if not term:
        return ()
    pairs = matching_pairs(term)
    explicit = term[0].value == "@"
    inputs, start = _head(scope, term, pairs, explicit)
    if not inputs or start == len(term):
        return as_value(inputs, explicit)
    args = _arguments(term, start, pairs)
    return args.residual(inputs, explicit) if args else ()


def partial_inputs(scope: Resolution, rhs: list[Token]) -> Parameters:
    """Bound the work for a module-level function such as `def sale := price 3`."""
    if len(rhs) > 65:
        return ()
    return _value(scope, rhs)
