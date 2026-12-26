"""Carry written subtype properties through the two sides of a product."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from typing import Protocol

from .case_terms import pattern_parts, separate
from .constructor_types import infix_product, product_fields, written_carrier
from .identifiers import canonical, components
from .library import BUILTINS
from .model import Span, Token
from .names import Exports, Shape
from .prop_types import PropNames
from .records import Projection
from .signature_terms import annotated, application
from .type_arguments import matched_operands, partition_arguments, signature_of
from .type_terms import (
    ARROWS,
    LOW_PRECEDENCE,
    group_indices,
    matching_pairs,
    result_forms,
    ungroup,
)


@dataclass(frozen=True, slots=True)
class Pair:
    first: Pair | None = None
    second: Pair | None = None
    property: bool = False
    first_proof: bool = False
    second_proof: bool = False
    polymorphic: bool = False


def _pair(t: list[Token], props: PropNames, local: Exports, depth: int) -> Pair | None:
    if depth >= 16:
        return None
    t = ungroup(t)
    if not t:
        return None
    pairs = matching_pairs(t)
    outer = group_indices(t, pairs, 0, len(t))
    if any(t[i].value in ARROWS | LOW_PRECEDENCE | {"⊕", "⟶"} for i in outer):
        return None
    if parts := infix_product(props, t):
        return Pair(
            _pair(parts[0], props, local, depth + 1), _pair(parts[1], props, local, depth + 1)
        )
    if any(t[i].value == "×" for i in outer):
        return _polymorphic(t, props, local, depth)
    return _bounded(t, props, local, depth)


def _bounded(t: list[Token], props: PropNames, local: Exports, depth: int) -> Pair | None:
    """Read both roles of a directly written subtype or finite index."""
    if (carrier := written_carrier(t)) is not None and (
        t[0].value == "{" or props.shape(t[0].value) == BUILTINS["Subtype"]
    ):
        proof = bool(carrier) and props.role(carrier, local) is True
        return Pair(_pair(carrier, props, local, depth + 1), property=True, first_proof=proof)
    name = t[0].value.removeprefix("_root_.")
    if name == "PProd" and t[0].value not in local:
        return _polymorphic(t, props, local, depth)
    if name in {"Fin", "Subtype"} and props.shape(t[0].value) == BUILTINS[name]:
        return Pair(property=True)
    return None


def _polymorphic(t: list[Token], props: PropNames, local: Exports, depth: int) -> Pair | None:
    # Unlike a subtype, PProd can carry a proof on either side.
    pair = product_fields(props, local, t)
    if not pair:
        return None
    a, b, x, y = pair
    if x is None or y is None:
        return None
    return Pair(
        _pair(a, props, local, depth + 1),
        _pair(b, props, local, depth + 1),
        first_proof=x,
        second_proof=y,
        polymorphic=True,
    )


def result_pair(typ: list[Token], props: PropNames, local: Exports) -> Pair | None:
    """Require visible, unambiguous fields and bounds."""
    if len(typ) > 256 or not any(
        t.value.removeprefix("_root_.") in {"×", "{", "Fin", "Subtype", "PProd"} for t in typ
    ):
        return None
    layouts = {_pair(section, props, local, 0) for section, _ in result_forms(typ)}
    layout = layouts.pop() if len(layouts) == 1 else None
    return (
        layout
        if layout and (layout.property or layout.polymorphic or layout.first or layout.second)
        else None
    )


def ascribed_pairs(n: Projection) -> Iterator[tuple[int, int, Pair]]:
    """Use the type written on a complete value, including inside an argument."""
    starts = {"⟨", "(", "if", "bif", "match", "by", "show", "fun", "λ"}
    for left, end in n.pairs.items():
        if left < n.body or n.tokens[left].value != "(" or end - left < 5:
            continue
        begin = left + 1
        if n.tokens[begin].value not in starts:
            continue
        # Skip grouped children. Only the last outer colon can mark the
        # type, since a conditional can introduce its own hypothesis.
        outer = group_indices(n.tokens, n.pairs, begin, end)
        colon = next((i for i in reversed(outer) if n.tokens[i].value == ":"), None)
        if colon is None or end - colon > 257:
            continue
        if layout := result_pair(n.tokens[colon + 1 : end], n.scope_at(colon), n.binders):
            yield begin, colon, layout


def _separator(n: Projection, first: int, end: int) -> int | None:
    comma = None
    while first < end:
        if n.tokens[first].value == ",":
            if comma is not None:
                return None
            comma = first
        first = n.pairs.get(first, first) + 1
    return comma


def _peel(n: Projection, first: int, stop: int) -> tuple[int, int]:
    while first < stop and n.tokens[first].value == "(" and n.pairs.get(first) == stop - 1:
        if _separator(n, first + 1, stop - 1) is not None:
            break
        first += 1
        stop -= 1
    return first, stop


def project_pair(n: Projection, first: int, stop: int, layout: Pair) -> None:
    """Require both fields and a complete child term before following it."""
    first, stop = _peel(n, first, stop)
    if first >= stop or n.pairs.get(first) != stop - 1:
        return
    opener = n.tokens[first].value
    if opener not in ({"⟨"} if layout.property or layout.polymorphic else {"⟨", "("}):
        return
    comma = _separator(n, first + 1, stop - 1)
    if comma is None or comma <= first + 1 or comma >= stop - 2:
        return
    n.argument(first + 1, comma, layout.first_proof)
    n.argument(comma + 1, stop - 1, layout.property or layout.second_proof)
    if layout.first:
        project_pair(n, first + 1, comma, layout.first)
    if layout.second:
        project_pair(n, comma + 1, stop - 1, layout.second)


_SELECT = {"fst": 0, "1": 0, "snd": 1, "2": 1}
_PAIRS = {"Prod.mk", "_root_.Prod.mk", "PProd.mk", "_root_.PProd.mk"}
Path = tuple[int, ...]


_PROJECT = {"Prod.fst", "PProd.fst", "Prod.snd", "PProd.snd"}


def _is_selector(t: Token) -> bool:
    return t.kind == "ident" and canonical(t.value).removeprefix("_root_.") in _PROJECT


def _suffix(tokens: list[Token], first: int, end: int) -> bool:
    return end - first >= 3 and tokens[end - 2].value == "." and tokens[end - 1].value in _SELECT


def selects_component(tokens: list[Token], first: int, end: int) -> bool:
    """A candidate still needs a visible, fully applied core projection."""
    if _suffix(tokens, first, end):
        return True
    return 1 < end - first <= 96 and any(map(_is_selector, tokens[first:end]))


def _self(args: list[list[Token]], explicit: bool) -> list[Token] | None:
    """Both core projections take {α} {β} self. A further argument calls the field."""
    named, positional = partition_arguments(args)
    if named.keys() - {"α", "β", "self"}:
        return None
    if explicit:
        for slot in ("α", "β"):
            if slot not in named and not next(positional, None):
                return None
    value = named.get("self") or next(positional, None)
    return value if not next(positional, None) else None


def _paths(items: list[list[Token]]) -> Iterator[tuple[list[Token], Path]]:
    """Lean nests larger tuples on the right."""
    for i, item in enumerate(items):
        last = i == len(items) - 1
        yield item, (1,) * i + (() if last else (0,))


class LocalProducts:
    """Trace a field only as far as a concrete product component.

    The halves need not have the same field order. In particular, the
    first member's expected type says nothing about the second member,
    or even about similarly named projections on non-products.
    """

    def __init__(self, n: Projection):
        self.n = n
        self.patterns: dict[int, tuple[Span, Path]] = {}
        self.typed: dict[int, Span] = {}
        self.remaining = 16 * len(n.tokens) + 192
        self.index = {t.start: i for i, t in enumerate(n.tokens)}

    def bind(self, first: int, assign: int, end: int) -> None:
        if not 2 <= assign - first <= 96 or self.n.tokens[assign].value != ":=":
            return
        pattern = self.n.tokens[first:assign]
        # A type annotation blocks borrowing a role for the whole binding.
        # A later projection can still select a particular product field.
        if pattern[0].kind == "ident" and pattern[1].value == ":":
            self.typed[first] = (assign + 1, end)
            return
        if pattern[0].value not in {"(", "⟨"} | _PAIRS:
            return
        self._pattern(pattern, (assign + 1, end))

    def _pattern(self, pattern: list[Token], source: Span) -> None:
        pending: list[tuple[list[Token], Path]] = [(pattern, ())]
        while pending:
            term, path = pending.pop()
            if len(term) == 1 and term[0].kind == "ident":
                if path:
                    self.patterns[self.index[term[0].start]] = source, path
                continue
            name, fields = pattern_parts(term)
            if name in {",", "⟨"} | _PAIRS and len(fields) >= 2:
                for child, steps in _paths(fields):
                    pending.append((child, path + steps))

    def _variable(self, t: Token, path: Path, sources: dict[int, Span]) -> tuple[Span, Path] | None:
        binder = self.n.local_binder(t)
        if binder is None:
            return None
        parts = components(canonical(t.value))
        name, suffix = next(parts, None), tuple(parts)
        if name != canonical(self.n.tokens[binder].value) or any(s not in _SELECT for s in suffix):
            return None
        path = tuple(_SELECT[s] for s in suffix) + path
        if binder in self.patterns:
            span, prefix = self.patterns[binder]
            return span, prefix + path
        if path and binder in self.typed:
            return self.typed[binder], path
        if binder in sources and path:
            return sources[binder], path
        return None

    def identity(self, term: list[Token]) -> list[Token]:
        if not 1 < len(term) <= 96:
            return []
        first = self.index[term[0].start]
        scope = self.n.scope_at(first)
        if not (call := scope._identity_call(term)):
            return []
        if call.name == "id" and any(
            t.kind == "ident" and canonical(t.value) == "id" and self.n.local_binder(t) is not None
            for t in term
        ):
            return []
        return scope._identity(term, self.n.visible_types(term, first))

    def _constructor(self, term: list[Token]) -> list[list[Token]]:
        if len(term) > 96 or not (call := application(term)):
            return []
        if call.name not in _PAIRS:
            return []
        first = self.index[term[0].start]
        scope = self.n.scope_at(first)
        if scope._find(call.name, None) or not (sig := signature_of(call.name, None)):
            return []
        pairs = matched_operands(sig.slots, call.args, call.explicit)
        return [part for slot, part in pairs if not slot.implicit]

    def applied(self, first: int, end: int, shape: Shape) -> None:
        """A typed PProd may also be written with its qualified constructor."""
        if not shape.polymorphic_product or end - first > 96:
            return
        term = self.n.tokens[first:end]
        if not any(t.value.removeprefix("_root_.") == "PProd.mk" for t in term):
            return
        if len(fields := self._constructor(term)) != 2:
            return
        for field, (_, proof) in zip(fields, shape.fields, strict=True):
            if proof is not None:
                self.n.argument(*self.span(field), proof)

    def _pair(self, term: list[Token], path: Path) -> tuple[Span, Path] | None:
        if inner := self.identity(term):
            return self.span(inner), path
        parts = separate(term)
        if len(parts) == 1:
            parts = self._constructor(term)
        if len(parts) < 2 or not all(parts):
            return None
        for part, steps in _paths(parts):
            if path[: len(steps)] == steps:
                return self.span(part), path[len(steps) :]
        return None

    def span(self, term: list[Token]) -> Span:
        return self.index[term[0].start], self.index[term[-1].start] + 1

    def _projection(self, term: list[Token], path: Path) -> tuple[Span, Path] | None:
        if not 1 < len(term) <= 96 or not any(map(_is_selector, term)):
            return None
        if not (call := application(term)) or call.name.removeprefix("_root_.") not in _PROJECT:
            return None
        head = next((t for t in term if canonical(t.value) == call.name), None)
        if head is None:
            return None
        scope = self.n.scope_at(self.index[head.start])
        if self.n.local_binder(head) is not None or scope._find(call.name, None):
            return None
        if part := _self(call.args, call.explicit):
            side = call.name.rpartition(".")[2]
            return self.span(part), (_SELECT[side],) + path
        return None

    def _step(
        self, term: list[Token], path: Path, sources: dict[int, Span]
    ) -> tuple[Span, Path] | None:
        if len(term) == 1 and term[0].kind == "ident":
            return self._variable(term[0], path, sources)
        if projected := self._projection(term, path):
            return projected
        if _suffix(term, 0, len(term)):
            return self.span(term[:-2]), (_SELECT[term[-1].value],) + path
        if path:
            return self._pair(term, path)
        return None

    def select(self, first: int, end: int, sources: dict[int, Span]) -> Span | None:
        path: Path = ()
        for _ in range(48):
            if not 0 < end - first <= 512 or len(path) > 96:
                break
            self.remaining -= end - first
            if self.remaining < 0:
                break
            term, _ = annotated(self.n.tokens[first:end])
            if not (step := self._step(term, path, sources)):
                break
            (a, b), path = step
            # Prod.mk's second argument can share the application's
            # final token. A component must still start later or end earlier.
            if a <= first and b >= end:
                break
            if not path:
                return a, b
            first, end = a, b
        return None


class LocalSources(Protocol):
    """Only lexical bindings and written products are needed to follow a return."""

    n: Projection
    products: LocalProducts
    sources: dict[int, Span]
    functions: dict[int, tuple[list[Token], Span]]

    def binder(self, token: Token) -> int | None: ...
