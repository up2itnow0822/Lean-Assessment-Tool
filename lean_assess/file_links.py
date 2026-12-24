"""Bind same-file references by source position before building the program graph."""

from __future__ import annotations

from bisect import bisect_left

from .file_methods import MethodLinks
from .free_names import Captures
from .identifiers import KEYWORDS, canonical, first_component
from .model import Program, Span, Token, contains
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


def _checked_names(
    n: Projection, program: Program, candidates: dict[int, str], local: set[int]
) -> None:
    for i in local:
        if i >= 2 and n.tokens[i - 1].value == n.tokens[i - 2].value == "`":
            # A checked quotation resolves the constant, even below a binder.
            program.targets[n.tokens[i].start] = (candidates[i],)


def _signature(n: Projection, program: Program, spans: list[Span]) -> None:
    if n.binders:
        signature = {
            i: canonical(t.value)
            for i, t in enumerate(n.tokens[: n.body])
            if t.kind == "ident"
            and "." in t.value
            and first_component(canonical(t.value)) in n.binders
            and not contains(spans, t.start)
        }
        if signature:
            MethodLinks(n, program).signature(signature)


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
    _signature(n, program, spans)
    if not candidates:
        return
    local = _local_positions(n, bindings, candidates, program)
    program.local_tokens.update(n.tokens[i].start for i in local)
    _checked_names(n, program, candidates, local)
    if local or any("." in name for name in candidates.values()):
        MethodLinks(n, program).record(candidates, local, typ)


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
