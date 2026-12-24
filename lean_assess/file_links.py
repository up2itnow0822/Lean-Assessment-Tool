"""Bind same-file references by source position before building the program graph."""

from __future__ import annotations

from bisect import bisect_left

from .free_names import Captures
from .identifiers import KEYWORDS, canonical, first_component
from .model import Program, Span, Token, contains
from .names import Declaration
from .receivers import Receivers
from .records import Projection
from .recursion import RecursiveGroups


def _selection(n: Projection, i: int, name: str, program: Program) -> None:
    """An explicit local renaming can supply a different lookup spelling."""
    scope = n.scope_at(i)
    if not scope.opened.active and not scope.opened.current:
        return
    choices = {key for key, selected in scope.opened.candidates(name) if selected}
    if choices:
        # A nearer definition in the current namespace takes precedence.
        resolved = scope.nominal(name)
        if resolved.startswith("_root_."):
            program.targets[n.tokens[i].start] = (resolved,)
        elif len(choices) > 1:
            program.targets[n.tokens[i].start] = ()


def _target(program: Program, t: Token, owner: Declaration, path: str) -> None:
    if owner.receiver_type.startswith("_root_."):
        program.targets[t.start] = (owner.receiver_type + "." + first_component(path),)


def _leading(n: Projection, i: int, typ: list[Token]) -> Declaration | None:
    """Require an explicit expected type before using an anonymous constructor."""
    t = n.tokens
    if i == n.body + 1:
        expected = typ
    elif i >= 5 and t[i - 2].value == ":=" and t[i - 4].value == ":":
        expected = t[i - 3 : i - 2]
    else:
        return None
    if expected and expected[0].kind == "ident":
        return n.scope_at(i).binding(expected, n.binders)
    return None


def _methods(
    n: Projection, program: Program, names: dict[int, str], local: set[int], typ: list[Token]
) -> None:
    """Allow v.add, (v).add and (v : T).add only with a known receiver."""
    t = n.tokens
    receivers = Receivers(n)
    uses = {i: names[i] for i in local if first_component(names[i]) != names[i]}
    for _, i, name, receiver in receivers.grouped_receivers(n.body):
        if i not in names:
            continue
        if receiver:
            _target(program, t[i], receiver, name)
        else:
            uses[i] = name
    if not uses:
        return
    for i, path, context in receivers.contexts(uses, typ):
        key = first_component(path)
        owner = context.get(key)
        if owner is None and key in n.props.variables:
            owner = n.props.variables[key][-1].declaration
        if owner:
            _target(program, t[i], owner, path[len(key) + 1 :])


def _labels(
    n: Projection, program: Program, names: dict[int, str], local: set[int], typ: list[Token]
) -> None:
    t = n.tokens
    for i in local:
        if i >= 2 and t[i - 1].value == t[i - 2].value == "`":
            # A checked quotation resolves the constant, even below a binder.
            program.targets[t[i].start] = (names[i],)
        elif i and t[i - 1].value == "." and (owner := _leading(n, i, typ)):
            _target(program, t[i], owner, names[i])


def _local_positions(
    n: Projection, bindings: RecursiveGroups, candidates: dict[int, str], program: Program
) -> set[int]:
    # Analyze the binder and its uses together. Restrict both to program
    # positions so a proof-only binding cannot mask a subsequent use.
    names = {first_component(name) for name in candidates.values()}
    free = Captures(n).free(names, bindings, positions=candidates)
    local = set(candidates)
    selected = n.props.opened.selections()
    for start in n.open_terms:
        selected.update(n.scope_at(start).opened.selections())
    for i, name in free:
        if name in n.binders or name in n.props.variables or i in n.open_labels:
            continue
        local.discard(i)
        if name in selected:
            _selection(n, i, candidates[i], program)
    return local


def source_links(
    n: Projection, bindings: RecursiveGroups, program: Program, spans: list[Span], typ: list[Token]
) -> None:
    """Keep local functions, arguments and pattern binders out of the file graph."""
    candidates = {
        i: canonical(t.value)
        for i, t in enumerate(n.tokens)
        if i >= n.body
        and t.kind == "ident"
        and t.value not in KEYWORDS
        and not contains(spans, t.start)
    }
    if not candidates:
        return
    local = _local_positions(n, bindings, candidates, program)
    program.local_tokens.update(n.tokens[i].start for i in local)
    _labels(n, program, candidates, local, typ)
    _methods(n, program, candidates, local, typ)


def compiler_links(program: Program) -> None:
    """Keep compiler names only inside identifiers surviving proof projection.

    A compound spelling such as `x.add` can contain a separate term span for
    `add`. Iterate ordered spans without scanning all names for every token.
    """
    hits = program.semantic.file_references
    if not hits:
        return
    spans = sorted(hits)
    for unit in program.units:
        for token in unit.tokens:
            if token.kind != "ident":
                continue
            start = bisect_left(spans, (token.start,))
            end = bisect_left(spans, (token.end,), lo=start)
            matches = [hits[k] for k in spans[start:end] if token.start < k[1] <= token.end]
            if matches:
                program.targets[token.start] = tuple(
                    "_root_." + canonical(name) for name in matches if name
                )
