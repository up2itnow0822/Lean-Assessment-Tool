"""Conservative source references and directed module cycles. No import resolution via IO."""

from __future__ import annotations

from collections.abc import Iterator
from itertools import groupby

from .catalog import module_key
from .evidence import Emitter, digest, observation, visible
from .file_links import compiler_links
from .graph import Graph, components
from .identifiers import KEYWORDS, canonical, first_component, parent_name
from .layout import ModuleIndex
from .model import Program, Unit
from .syntax import outer_indices


def _field_positions(unit: Unit) -> set[int]:
    body = unit.body
    if unit.kind in {"inductive", "coinductive"}:
        return {
            body[i + 1].start
            for i in outer_indices(body)
            if body[i].value == "|" and i + 1 < len(body)
        }
    if unit.kind not in {"class", "structure"}:
        return set()
    return {
        body[i].start
        for i in outer_indices(body)
        if body[i].kind == "ident" and i + 1 < len(body) and body[i + 1].value == ":"
    }


def _binders(unit: Unit) -> set[str]:
    """Ignore local names that merely coincide with other declarations."""
    shadowed = set()
    header = unit.header
    for i in outer_indices(header):
        if header[i].value == ":":
            break
        if header[i].value in {"(", "{", "⦃", "["}:
            for j in range(i + 1, len(header)):
                if header[j].kind != "ident":
                    break
                if header[i].value != "[" or j + 1 < len(header) and header[j + 1].value == ":":
                    shadowed.add(canonical(header[j].value))
    return shadowed


def _reference(value: str, names: dict[str, str | None], ns: str) -> str | None:
    if value.startswith("_root_."):
        key = value.removeprefix("_root_.")
        return names.get(key)
    for candidate in (value, first_component(value)):
        prefix = ns
        while prefix:
            name = prefix + "." + candidate
            if name in names:
                return names[name]
            prefix = parent_name(prefix)
        if candidate in names:
            return names[candidate]
    return None


def _reference_names(unit: Unit, program: Program) -> Iterator[str]:
    """Field names enter scope for later fields, after their own types."""
    local = _binders(unit)
    fields = _field_positions(unit)
    previous_field = ""
    for token in unit.tokens:
        if token.start <= unit.keyword.start or token == unit.name_token:
            continue
        if token.start in fields:
            if previous_field:
                local.add(previous_field)
            previous_field = canonical(token.value)
        elif token.start in program.targets:
            yield from program.targets[token.start]
        elif (
            token.kind != "ident" or token.value in KEYWORDS or token.start in program.local_tokens
        ):
            continue
        elif first_component(value := canonical(token.value)) not in local:
            yield value


def _references(unit: Unit, names: dict[str, str | None], program: Program) -> set[str]:
    refs = set()
    ns = parent_name(canonical(unit.name))
    for value in _reference_names(unit, program):
        target = _reference(value, names, ns)
        if target and target != unit.name:
            refs.add(target)
    return refs


def _group_start(unit: Unit) -> int:
    return unit.keyword.start if unit.mutual is None else unit.mutual


def _links(program: Program, lookup: dict[str, str | None]) -> Iterator[set[str]]:
    """Only earlier declarations and members of this mutual block are in scope."""
    visible: dict[str, str | None] = {}
    for _, items in groupby(program.units, _group_start):
        group = list(items)
        for unit in group:
            if not unit.name.startswith("<"):
                key = canonical(unit.name)
                visible[key] = lookup[key]
        for unit in group:
            yield _references(unit, visible, program)


def check_cohesion(out: Emitter, rows: list[dict]) -> dict:
    compiler_links(out.program)
    named = [u for u in out.program.units if not u.name.startswith("<")]
    lookup: dict[str, str | None] = {}
    for unit in named:
        # Reports store references by spelling. An exact duplicate still
        # has one spelling for the viewer to show as a disabled entry.
        # Multiple equivalent spellings have no unique label. Block lookup
        # here without falling through to an enclosing namespace.
        key = canonical(unit.name)
        if key not in lookup:
            lookup[key] = unit.name
        elif lookup[key] != unit.name:
            lookup[key] = None
    graph: Graph = {u.name: set() for u in named}
    links = 0
    for unit, row, refs in zip(out.program.units, rows, _links(out.program, lookup), strict=True):
        row["references"] = sorted(refs)
        if unit.name not in graph:
            continue
        graph[unit.name].update(refs)
        for ref in refs:
            graph[ref].add(unit.name)
        links += len(refs)
        if len(refs) > out.policy.dependencies:
            out.add(
                "COH003", unit.keyword, f"References {len(refs)} other local definitions.", unit
            )
    return _measure(out, named, graph, links)


def _measure(out: Emitter, named: list[Unit], graph: Graph, links: int) -> dict:
    groups = list(components(graph))
    biggest = max(map(len, groups), default=0)
    if len(graph) >= out.policy.cohesion_minimum and len(groups) >= 3 and biggest * 2 < len(graph):
        out.add(
            "COH002",
            named[0].keyword,
            f"{len(groups)} groups among {len(graph)} named declarations. "
            f"The largest contains {biggest}. Only explicit local references count.",
            anchor="groups",
        )
    exposed = [u for u in named if u.public]
    if len(exposed) > out.policy.public_limit:
        out.add(
            "COH004",
            exposed[0].keyword,
            f"{len(exposed)} public declarations in this file.",
            anchor="api",
        )
    return {
        "named": len(graph),
        "links": links,
        "groups": len(groups),
        "largest_group": biggest,
        "public": len(exposed),
    }


def _cycle(path: str, imp: dict, group: set[str]) -> dict:
    place = {
        "path": path,
        "line": imp["line"],
        "column": imp["column"],
        "end_column": imp["column"] + len(imp["name"]),
        "declaration": "<module>",
        "excerpt": "import " + visible(imp["name"]),
    }
    detail = f"{imp['name']} links a cycle involving " + ", ".join(sorted(group)[:6])
    return observation("COH001", place, detail, digest([path, "COH001", imp["name"]]))


def _cycle_groups(
    edges: Graph, locations: dict, findings: list[dict], ignore: tuple[str, ...]
) -> list[list[str]]:
    cycles = []
    for group in components(edges):
        first = min(group)
        if len(group) == 1 and first not in edges[first]:
            continue
        cycles.append(sorted(group))
        if "COH001" not in ignore:
            for src in sorted(group):
                dst = min(group & edges[src])
                findings.append(_cycle(src, locations[src, dst], group))
    return cycles


def module_graph(
    files: list[dict], findings: list[dict], ignore: tuple[str, ...], roots: tuple[str, ...] = ()
) -> dict:
    lookup = ModuleIndex((f["path"] for f in files), roots)
    programs = {f["path"] for f in files if f["units"]}
    edges: Graph = {}
    locations = {}
    for f in files:
        path = f["path"]
        edges[path] = set()
        for imp in f["imports"]:
            target = lookup.resolve(module_key(imp["name"]), path)
            if target is not None and path in programs and target in programs:
                edges[path].add(target)
                locations[path, target] = imp
        f["local_imports"] = sorted(edges[path])
    cycles = _cycle_groups(edges, locations, findings, ignore)
    return {"local_edges": sum(map(len, edges.values())), "cycle_groups": cycles, **lookup.notes()}
