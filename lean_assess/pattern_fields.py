"""Read simple fields of one directly matched, known constructor."""

from __future__ import annotations

from collections.abc import Iterator

from .identifiers import canonical
from .input_roles import domains
from .model import Token
from .names import Declaration, PatternFields
from .records import Projection
from .syntax import outer_indices
from .type_terms import arrow_domains, typed_binders, ungroup


def _subjects(n: Projection, typ: list[Token]) -> list[list[Token]]:
    t, first = n.tokens, n.body
    if first >= len(t):
        return []
    if t[first].value == "|":
        return [domain for _, domain in domains(typ)]
    if t[first].value != "match" or first + 2 >= len(t) or t[first + 2].value != "with":
        return []
    subject = canonical(t[first + 1].value)
    params = {canonical(k): v for k, v in typed_binders(t[:first])}
    return [params[subject]] if subject in params else []


def _markers(n: Projection) -> Iterator[int]:
    """A nested term may have its own bars. Resume at the next aligned outer arm."""
    column = None
    nested = False
    for i in outer_indices(n.tokens, n.body):
        t = n.tokens[i]
        if t.value == "|":
            if column is None:
                column = t.column
            if t.column == column and t.line > n.tokens[i - 1].line:
                nested = False
        if nested:
            continue
        if t.value in {"where", "termination_by", "decreasing_by"}:
            return
        if i != n.body and t.value in {"match", "match?", "fun", "λ", "do", "by"}:
            nested = True
        else:
            yield i


def _patterns(n: Projection) -> Iterator[tuple[int, int, int, int]]:
    """Match commas at the arm's own depth. A nested match has its own subject."""
    starts = []
    for i in _markers(n):
        word = n.tokens[i].value
        if word == "|":
            starts = [i]
        elif word == "," and starts:
            starts.append(i)
        elif word == "=>" and starts:
            for k, (left, right) in enumerate(zip(starts, [*starts[1:], i], strict=True)):
                if left + 1 < right <= left + 96:
                    yield starts[0], k, left + 1, right
            starts = []


def _arguments(n: Projection, start: int, stop: int) -> tuple[list[int], dict[str, int]] | None:
    """Keep a pattern binder's original token position, even after reordering."""
    positional = []
    named = {}
    t = n.tokens
    i = start
    while i < stop:
        if i in n.pairs:
            close = n.pairs[i]
            if t[i].value == "(" and close >= i + 4 and t[i + 2].value == ":=":
                name = canonical(t[i + 1].value)
                if name in named:
                    return None
                named[name] = i + 3 if close == i + 4 else i
            else:
                # A nested pattern takes one position. Do not assume the
                # types of its children when resolving a later sibling.
                positional.append(i)
            i = close + 1
        elif t[i].kind in {"ident", "number", "literal"} or t[i].value == "_":
            positional.append(i)
            i += 1
        else:
            return None
    return positional, named


def _bind(n: Projection, fields: PatternFields, start: int, stop: int) -> dict[int, Declaration]:
    args = _arguments(n, start, stop)
    if not args:
        return {}
    positional, named = args
    if len(named) + len(positional) != len(fields) or not named.keys() <= {k for k, _, _ in fields}:
        return {}
    rest = iter(positional)
    values = {}
    for label, owner, inputs in fields:
        at = named[label] if label in named else next(rest, -1)
        if at < 0 or n.tokens[at].kind != "ident" or n.tokens[at].value == "_":
            continue
        if inputs or owner.startswith("_root_."):
            values[at] = Declaration(False, receiver_type=owner, inputs=inputs)
    return values


def _fields(n: Projection, owner: str, start: int, stop: int) -> dict[int, Declaration]:
    """A dot selects a constructor. Other names need an unambiguous resolution."""
    t = n.tokens
    dotted = t[start].value == "."
    key = start + int(dotted)
    if key >= stop:
        return {}
    name = canonical(t[key].value)
    name = owner + "." + name if dotted else n.scope_at(key).nominal(name)
    full = name.removeprefix("_root_.")
    if full.rpartition(".")[0] != owner:
        return {}
    if full in n.props.names.ambiguous:
        return {}
    ctor = n.props.names.internal.get(full)
    if not ctor or not ctor.pattern_fields:
        return {}
    return _bind(n, ctor.pattern_fields, key + 1, stop)


def _owner(n: Projection, typ: list[Token]) -> str:
    domain = ungroup(typ)
    if not domain or not all(t.kind == "ident" for t in domain):
        return ""
    name = canonical(domain[0].value)
    owner = n.scope_at(n.body).nominal(name).removeprefix("_root_.")
    if name in n.binders or owner in n.props.names.ambiguous or owner not in n.props.names.internal:
        return ""
    return owner


def matched_fields(n: Projection, typ: list[Token]) -> dict[int, tuple[int, Declaration]]:
    """Each equation argument has its own domain, even when a sibling is destructured."""
    subjects = _subjects(n, typ)
    if not subjects:
        return {}
    result = {}
    for arm, k, first, stop in _patterns(n):
        if k >= len(subjects) or len(subjects[k]) > 96:
            continue
        domain = subjects[k]
        if stop == first + 1 and n.tokens[first].kind == "ident":
            if n.tokens[first].value != "_" and not arrow_domains(domain):
                result[first] = arm, n.scope_at(first).binding(domain, n.binders)
        elif owner := _owner(n, domain):
            for at, decl in _fields(n, owner, first, stop).items():
                result[at] = arm, decl
    return result
