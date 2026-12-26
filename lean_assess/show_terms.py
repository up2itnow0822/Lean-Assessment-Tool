"""Distinguish explicitly shown evidence from explicitly typed executable terms."""

from __future__ import annotations

from typing import Protocol

from .input_roles import input_shape
from .local_terms import grouped_value, term_end
from .model import Token
from .names import Exports, Shape
from .prop_types import PropNames
from .records import Projection
from .recursive_layout import RESULT_TAIL, Scope
from .signature_terms import annotated, tactic_result
from .type_ascriptions import ascribed_domain, ascription, show_separator, shown_domain, standalone
from .type_terms import group_span, returned_binding, ungroup


class TermContext(Protocol):
    """Resolve a written domain using only the locals in scope at that term."""

    def context(self, domain: list[Token]) -> Exports: ...
    def role(self, i: int, domain: list[Token]) -> bool | None: ...


def shown_proof(
    rhs: list[Token], scope: PropNames, binders: Exports, types: TermContext | None = None
) -> bool:
    """Only treat a whole initializer as evidence when its entire result is shown."""
    if types is None and rhs and rhs[0].value == "(" and (domain := ascribed_domain(rhs)):
        return scope.proposition(domain, binders)
    if not any(t.value == "show" for t in rhs[:32]):
        return False
    domain = shown_domain(ungroup(rhs))
    return bool(domain) and scope.proposition(domain, types.context(domain) if types else binders)


def grouped_role(n: Projection, types: TermContext, i: int) -> bool | None:
    """A parenthesized tactic can give its own result an explicit type.

    The final exact term of `(by let ...; exact show Nat from ...)`
    determines this result even in a match subject. Never take the type
    of a local binding or an intermediate goal for that of the tactic.
    """
    if grouped_value(n.tokens, n.pairs, i, n.scope_at(i)):
        return False
    end = n.pairs.get(i - 1)
    if end is None or n.tokens[i - 1].value != "(" or end - i > 96:
        return None
    if term_end(n.tokens, i) != end:
        return None
    if result := tactic_result(n.tokens[i:end]):
        _, domain = annotated(result[1])
        if domain:
            return types.role(i, domain)
    return None


def _exact_value(n: Projection, first: int, end: int) -> tuple[int, int]:
    """An exact step that closes the whole goal returns its operand."""
    while first + 2 < end and n.tokens[first].value == "by":
        i = first + 1
        if n.tokens[i].value == "{" and n.pairs.get(i) == end - 1:
            i, end = i + 1, end - 1
        if i >= end or n.tokens[i].value != "exact":
            break
        first, end = group_span(n.tokens, n.pairs, i + 1, end)
        n.argument(first, end, False)
    return first, end


def _data_term(
    n: Projection, first: int, end: int, returned: set[int], shape: Shape | None
) -> None:
    """In `have x := value; x`, the value inherits the term's data type."""
    n.argument(first, end, False, shape)
    if end - first > 512:
        return
    first, end = group_span(n.tokens, n.pairs, first, end)
    first, end = _exact_value(n, first, end)
    if first < end and n.tokens[first].value == "have" and returned_binding(n.tokens[first:end]):
        returned.add(first)


def _ascribed_results(n: Projection, types: TermContext, native: bool) -> set[int]:
    returned: set[int] = set()
    for left, end in n.pairs.items():
        if left < n.body or n.tokens[left].value != "(":
            continue
        if domain := ascription(n.tokens, n.pairs, left, end):
            role = types.role(left, domain)
            if role is False:
                shape = (
                    None if native else input_shape(n.scope_at(left), domain, types.context(domain))
                )
                _data_term(n, left + 1, end - len(domain) - 1, returned, shape)
            elif role and not native:
                n.hide(left, end + 1)
    return returned


def _shown_end(n: Projection, show: int, first: int) -> int:
    """An enclosing initializer bounds the term, even on a shared line.

    Its own separators still matter. In particular a leading parenthesis
    can open a tuple, with a comma before the matching close.
    """
    tokens = n.tokens
    limit = n.initializer_limits.get(show, len(tokens))
    scope = Scope(0)
    i = first
    while i < limit and i - first <= 512:
        if tokens[i].value in RESULT_TAIL or scope.ended(tokens[i], tokens[i - 1].value):
            break
        i = n.pairs.get(i, i) + 1
    return i


def _show_proof(n: Projection, i: int, first: int) -> int | None:
    if not i or n.tokens[i - 1].value != "(":
        return None
    close = n.pairs.get(i - 1)
    if close is None or not standalone(n.tokens, n.pairs, first, close):
        return None
    n.hide(i - 1, close + 1)
    return close + 1


def explicit_results(n: Projection, types: TermContext, native: bool) -> set[int]:
    """Mark data tactics and proof operands while preserving adjacent program terms."""
    returned = _ascribed_results(n, types, native)
    t = n.tokens
    covered = n.body
    for i in range(n.body, len(t)):
        if i < covered or t[i].value != "show":
            continue
        if (separator := show_separator(t, i, n.pairs)) is None:
            continue
        domain = t[i + 1 : separator]
        role = types.role(i, domain)
        first = separator + int(t[separator].value == "from")
        if role is False:
            shape = None if native else input_shape(n.scope_at(i), domain, types.context(domain))
            _data_term(n, first, _shown_end(n, i, first), returned, shape)
        elif role and not native:
            covered = _show_proof(n, i, first) or covered
    return returned
