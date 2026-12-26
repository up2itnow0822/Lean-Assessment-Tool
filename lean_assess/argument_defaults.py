"""Review an explicit optParam value in the same scope as an ordinary default."""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterator
from typing import NamedTuple

from .callbacks import BinderScope
from .domain_names import Earlier, default_values
from .identifiers import canonical
from .input_roles import arrow_groups, binder_layout, input_domain
from .local_terms import binding_separator
from .model import Token
from .records import Projection
from .specialization import optional_parts
from .syntax import LOCAL_BINDINGS
from .type_terms import lambda_arrow


class Initializer(NamedTuple):
    scope: BinderScope
    binder: int
    first: int
    end: int
    typ: list[Token]


def _explicit(
    n: Projection, scope: BinderScope, typ: list[Token], names: list[str]
) -> Iterator[Initializer]:
    carrier, value = input_domain(scope.props, typ, scope.local)
    if value and (parts := optional_parts(typ)) and parts[0].removeprefix("_root_.") == "optParam":
        first = bisect_left(n.tokens, value[0].start, key=lambda t: t.start)
        domain = bisect_left(n.tokens, typ[0].start, key=lambda t: t.start)
        # A typed binder starts with "(name :". Anonymous arrow domains
        # have no identifier and therefore no compiler binder position.
        binder = -1
        if names and domain > len(names) and n.tokens[domain - 1].value == ":":
            binder = n.tokens[domain - len(names) - 1].start
        yield Initializer(scope, binder, first, first + len(value), carrier)
    if names:
        scope.extend([Earlier(names, carrier)])


def _arrows(n: Projection, outer: BinderScope, typ: list[Token]) -> Iterator[Initializer]:
    scope = BinderScope(outer.props, outer.local)
    scope.callbacks.update(outer.callbacks)
    for fields, _ in arrow_groups(typ):
        if fields:
            names = [canonical(name) for name, _ in fields if name != "_"]
            yield from _explicit(n, scope, fields[0][1], names)


def initializers(n: Projection, result: list[Token]) -> Iterator[Initializer]:
    """Each group sees earlier names, never itself or a later shadow."""
    head = n.tokens[: n.body]
    ordinary = BinderScope(n.props)
    for binder, first, end, typ, earlier in default_values(
        head, n.parameters_start, n.parameters_end
    ):
        ordinary.extend(earlier)
        yield Initializer(ordinary, binder, first, end, typ)
    if not any(t.value.endswith("optParam") for t in head):
        return
    head = head[n.parameters_start : n.parameters_end]
    yield from _groups(n, BinderScope(n.props), head, result, False)


def _groups(
    n: Projection, scope: BinderScope, head: list[Token], result: list[Token], local: bool
) -> Iterator[Initializer]:
    for fields, _, assigned in binder_layout(head):
        if not fields:
            break
        domain = fields[0][1]
        if local and assigned:
            first = bisect_left(n.tokens, assigned[0].start, key=lambda t: t.start)
            binder = first - 2 - len(domain) - len(fields) if domain else first - 2
            yield Initializer(scope, n.tokens[binder].start, first, first + len(assigned), domain)
        if any(t.value.endswith("optParam") for t in domain):
            yield from _arrows(n, scope, domain)
        yield from _explicit(
            n, scope, domain, [canonical(name) for name, _ in fields if name != "_"]
        )
    yield from _arrows(n, scope, result)
    yield from _explicit(n, scope, result, [])


def _header(tokens: list[Token], i: int, pairs: dict[int, int]) -> tuple[list[Token], list[Token]]:
    if tokens[i].value in {"λ", "fun"}:
        head = tokens[i + 1 : i + 97]
        k = lambda_arrow(head)
        return (head[:k], []) if k is not None else ([], [])
    start = i + 1
    if start < len(tokens) and tokens[start].value in {"rec", "mut"}:
        start += 1
    first = start + 1
    if (
        first >= len(tokens)
        or tokens[start].kind != "ident"
        or tokens[first].value not in {"(", "{", "⦃", "[", ":"}
    ):
        return [], []
    end = binding_separator(tokens, i)
    if end is None:
        return [], []
    j = first
    while j < end and j in pairs:
        j = pairs[j] + 1
    result = tokens[j + 1 : end] if j < end else []
    return tokens[first:j], result


def local_defaults(n: Projection, native: dict[int, bool]) -> None:
    """Leave local initializers in their lexical context with a known goal."""
    t = n.tokens
    for i in range(n.body, len(t)):
        if t[i].value not in LOCAL_BINDINGS and t[i].value not in {"λ", "fun"}:
            continue
        head, result = _header(t, i, n.pairs)
        if not any(w.value == ":=" or w.value.endswith("optParam") for w in head + result):
            continue
        scope = BinderScope(n.scope_at(i), n.visible_types(head + result, i))
        for env, binder, first, end, domain in _groups(n, scope, head, result, True):
            proof = native.get(binder)
            if proof is None:
                proof = env.props.role(domain, env.local)
            if proof is not None:
                n.argument(first, end, proof)
