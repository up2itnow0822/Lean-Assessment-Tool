"""Bind same-file references by source position before building the program graph."""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterator

from .domain_names import local_indices, parameter_ranges
from .file_methods import MethodLinks
from .free_names import Captures
from .identifiers import KEYWORDS, canonical, first_component, parent_name
from .model import Program, Token, contains
from .records import Projection
from .recursion import RecursiveGroups
from .resolution import Resolution
from .result_terms import ResultTerms
from .signature_containers import named_projection
from .tactic_names import tactic_command
from .type_terms import matching_pairs


def _link_targets(scope: Resolution, name: str) -> set[str]:
    """A nearer imported name can disprove a same-file match."""
    if name.startswith("_root_."):
        return {name[7:]}
    prefix = canonical(scope.namespace.removesuffix("."))
    while prefix:
        target = prefix + "." + name
        if scope.link_name(target):
            return {target}
        prefix = parent_name(prefix)
    qualified = first_component(name) != name
    matches = {name} if scope.link_name(name) else set()
    if qualified and matches:
        return matches
    for key, selected in scope.opened.candidates(name):
        if scope.link_name(key, selected or qualified):
            matches.add(key)
    return matches


def _in_scope(scope: Resolution) -> bool:
    return bool(scope.namespace or scope.opened.active or scope.opened.current)


def _selection(n: Projection, i: int, name: str, program: Program) -> None:
    """Let type checking decide between competing root and opened names."""
    if i and n.tokens[i - 1].value == ".":
        # A leading dot asks for a member of the expected type. A known
        # receiver or an elaborated term can still supply that member.
        # A default argument was already visited as its own typed expression.
        program.targets.setdefault(n.tokens[i].start, ())
        return
    scope = n.scope_at(i)
    # Even a root-level default can refer to a name subsequently
    # shadowed by its own parameter or a later one. Resolve it here.
    if "." not in name and n.parameters_start and not _in_scope(scope) and name not in n.binders:
        return
    choices = _link_targets(scope, name)
    if choices:
        targets = ("_root_." + choices.pop(),) if len(choices) == 1 else ()
        program.targets[n.tokens[i].start] = targets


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
        if name in n.binders or n.props.section_variable(name) or i in n.open_labels:
            continue
        local.discard(i)
        # A qualified library constant can have a first component that
        # matches a local value. Resolve the full name before assuming a method.
        if (
            name in selected
            or name in n.props.names.leaves
            or candidates[i].rpartition(".")[2] in n.props.names.leaves
        ):
            _selection(n, i, candidates[i], program)
    return local


def _checked_names(
    n: Projection, program: Program, candidates: dict[int, str], local: set[int]
) -> None:
    for i in local:
        if i >= 2 and n.tokens[i - 1].value == n.tokens[i - 2].value == "`":
            # A checked quotation resolves the constant, even below a binder.
            program.targets[n.tokens[i].start] = (candidates[i],)
            _selection(n, i, candidates[i], program)


def _header_names(body: ResultTerms) -> Iterator[tuple[int, str]]:
    """Yield visible signature names outside separately projected defaults."""
    n = body.source
    skip = 0
    for i in range(n.parameters_start, min(n.body, len(n.tokens))):
        skip = n.default_ends.get(i, skip)
        if i < skip:
            continue
        t = n.tokens[i]
        if t.kind != "ident" or t.value in KEYWORDS or i in n.open_labels:
            continue
        if not contains(body.spans, t.start):
            yield i, canonical(t.value)


def _signature_locals(n: Projection) -> tuple[set[int], dict[str, int]]:
    """Separate nested names from parameters visible in later groups."""
    start = n.parameters_start
    head = n.tokens[start : n.body]
    labels = {start + i for i in local_indices(head, matching_pairs(head))}
    labels.update(start + i for i in range(1, len(head)) if tactic_command(head, i))
    # In f (fee := fee), only the second fee can refer to another definition.
    # Mark labels explicitly so the graph cannot resolve them on its fallback path.
    labels.update(
        start + i
        for i in range(1, len(head) - 1)
        if head[i + 1].value == ":=" and head[i - 1].value in {"(", "{", ",", "with", "where"}
    )
    visible: dict[str, int] = {}
    for i, first in parameter_ranges(n.tokens, n.pairs, start, n.parameters_end):
        labels.add(i)
        visible.setdefault(canonical(n.tokens[i].value), first)
    return labels, visible


def _header_reference(
    n: Projection, program: Program, selected: set[str], i: int, name: str
) -> bool:
    """Record selections and leave a possible receiver for the method pass."""
    leaves = n.props.names.leaves
    key = first_component(name)
    if name in selected or key in leaves or name.rpartition(".")[2] in leaves:
        _selection(n, i, name, program)
    # A projection can follow a qualified value such as Depot.stock.fst.
    # The method pass resolves the longest visible prefix, including _root_.
    return key in leaves or named_projection(n.tokens[i])


def _signature(body: ResultTerms, program: Program) -> None:
    n = body.source
    if not n.parameters_start:
        return
    selected = n.props.opened.selections()
    signature: dict[int, str] = {}
    labels, visible = _signature_locals(n)
    for i, name in _header_names(body):
        key = first_component(name)
        start = n.tokens[i].start
        if i in labels:
            program.local_tokens.add(start)
            if start not in n.receiver_bindings:
                continue
        elif n.tokens[i - 1].value == ".":
            # Store only members on surviving signature tokens. A projection
            # in an excluded proof must not recreate a dependency.
            signature[i] = name
            program.targets.setdefault(start, ())
            continue
        elif visible.get(key, n.body) <= i or n.props.section_variable(key):
            program.local_tokens.add(start)
        elif not _header_reference(n, program, selected, i, name):
            continue
        if "." in name:
            signature[i] = name
    if signature:
        shadows = {n.tokens[i].start for i in labels}
        MethodLinks(body, program).signature(signature, shadows)


def source_links(
    body: ResultTerms, bindings: RecursiveGroups, program: Program, typ: list[Token]
) -> None:
    """Keep local functions, arguments and pattern binders out of the file graph."""
    n = body.source
    candidates = {
        i: canonical(n.tokens[i].value)
        for i in body.positions
        if n.tokens[i].kind == "ident" and n.tokens[i].value not in KEYWORDS
    }
    _signature(body, program)
    # Lean can resolve the label in `open A hiding fee`. This is a name
    # being excluded, not a program reference to A.fee.
    program.open_labels.update(n.tokens[i].start for i in n.open_labels)
    if not candidates:
        return
    local = _local_positions(n, bindings, candidates, program)
    program.local_tokens.update(n.tokens[i].start for i in local)
    _checked_names(n, program, candidates, local)
    if local or any(
        "." in name or (i and n.tokens[i - 1].value == ".") for i, name in candidates.items()
    ):
        MethodLinks(body, program).record(candidates, local, typ)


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
            if token.kind != "ident" or token.start in program.open_labels:
                continue
            start = bisect_left(spans, (token.start,))
            end = bisect_left(spans, (token.end,), lo=start)
            matches = [hits[k] for k in spans[start:end] if token.start < k[1] <= token.end]
            if matches:
                program.targets[token.start] = tuple(
                    "_root_." + canonical(name) for name in matches if name
                )
