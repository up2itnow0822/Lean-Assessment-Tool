"""Read simple fields of one directly matched, known constructor."""

from __future__ import annotations

from .identifiers import canonical
from .model import Token
from .names import Declaration, PatternFields
from .records import Projection
from .syntax import outer_indices
from .type_terms import arrow_domains, typed_binders, ungroup


def _subject(n: Projection, typ: list[Token]) -> list[Token]:
    t, first = n.tokens, n.body
    if t[first].value == "|":
        domains = arrow_domains(typ)
        return domains[0] if domains else []
    if t[first].value != "match" or first + 2 >= len(t) or t[first + 2].value != "with":
        return []
    subject = canonical(t[first + 1].value)
    params = {canonical(k): v for k, v in typed_binders(t[:first])}
    return params.get(subject, [])


def _arguments(n: Projection, start: int, stop: int) -> tuple[list[int], dict[str, int]] | None:
    """Keep a pattern binder's original token position, even after reordering."""
    positional = []
    named = {}
    t = n.tokens
    i = start
    while i < stop:
        if t[i].kind == "ident" or t[i].value == "_":
            positional.append(i)
            i += 1
        elif (
            t[i].value == "("
            and n.pairs.get(i) == i + 4
            and t[i + 2].value == ":="
            and (t[i + 3].kind == "ident" or t[i + 3].value == "_")
        ):
            name = canonical(t[i + 1].value)
            if name in named:
                return None
            named[name] = i + 3
            i += 5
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
        if at < 0 or n.tokens[at].value == "_":
            continue
        if inputs or owner.startswith("_root_."):
            values[at] = Declaration(False, receiver_type=owner, inputs=inputs)
    return values


def _fields(n: Projection, owner: str, start: int, stop: int) -> dict[int, Declaration]:
    """A dot selects a constructor of the subject's type. A bare name may be a variable."""
    t = n.tokens
    dotted = t[start].value == "."
    key = start + int(dotted)
    if key >= stop:
        return {}
    name = canonical(t[key].value)
    if dotted:
        name = owner + "." + name
    elif name.removeprefix("_root_.").rpartition(".")[0] != owner:
        return {}
    full = name.removeprefix("_root_.")
    if full in n.props.names.ambiguous:
        return {}
    ctor = n.props.names.internal.get(full)
    if not ctor or not ctor.pattern_fields:
        return {}
    return _bind(n, ctor.pattern_fields, key + 1, stop)


def _owner(n: Projection, typ: list[Token]) -> str:
    if n.body >= len(n.tokens):
        return ""
    domain = ungroup(_subject(n, typ))
    if len(domain) != 1 or domain[0].kind != "ident":
        return ""
    name = canonical(domain[0].value)
    owner = n.scope_at(n.body).nominal(name).removeprefix("_root_.")
    if name in n.binders or owner in n.props.names.ambiguous or owner not in n.props.names.internal:
        return ""
    return owner


def matched_fields(n: Projection, typ: list[Token]) -> dict[int, tuple[int, Declaration]]:
    """Stop at nested alternatives. Their subject might have another type."""
    owner = _owner(n, typ)
    if not owner:
        return {}
    result = {}
    arm = None
    for i in outer_indices(n.tokens, n.body):
        word = n.tokens[i].value
        if i != n.body and word in {"match", "match?", "fun", "λ", "do", "by", "where"}:
            break
        if word == "|":
            arm = i
        elif word == "=>" and arm is not None:
            if arm + 1 < i <= arm + 96:
                for at, decl in _fields(n, owner, arm + 1, i).items():
                    result[at] = arm, decl
            arm = None
    return result
