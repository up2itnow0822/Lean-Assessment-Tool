"""Conservative source references and directed module cycles. No import resolution via IO."""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterator

from .evidence import Emitter, digest, observation, visible
from .model import Unit
from .syntax import outer_indices

Graph = dict[str, set[str]]


def _postorder(edges: Graph) -> list[str]:
    visited = set()
    order = []
    for first in sorted(edges):
        if first in visited:
            continue
        stack = [(first, False)]
        while stack:
            node, leaving = stack.pop()
            if leaving:
                order.append(node)
            elif node not in visited:
                visited.add(node)
                stack.append((node, True))
                stack.extend((v, False) for v in sorted(edges[node]) if v not in visited)
    return order


def _components(edges: Graph) -> Iterator[set[str]]:
    """Iterative Kosaraju traversal also works for deep import chains."""
    reverse: Graph = {k: set() for k in edges}
    for k, values in edges.items():
        for v in values:
            reverse[v].add(k)
    visited = set()
    for node in reversed(_postorder(edges)):
        if node in visited:
            continue
        todo, group = [node], set()
        while todo:
            v = todo.pop()
            if v not in visited:
                visited.add(v)
                group.add(v)
                todo.extend(reverse[v] - visited)
        yield group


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
                    shadowed.add(header[j].value)
    return shadowed


def _reference(value: str, names: set[str], ns: str) -> str | None:
    if value.startswith("_root_."):
        key = value.removeprefix("_root_.")
        return key if key in names else None
    for candidate in (value, value.partition(".")[0]):
        prefix = ns
        while prefix:
            name = prefix + "." + candidate
            if name in names:
                return name
            prefix = prefix.rpartition(".")[0]
        if candidate in names:
            return candidate
    return None


def _references(unit: Unit, names: set[str]) -> set[str]:
    refs = set()
    local = _binders(unit)
    ns = unit.name.rpartition(".")[0]
    binding = False
    for token in unit.tokens:
        if token.start <= unit.keyword.start:
            continue
        if token.value in {"fun", "let", "have", "for"}:
            binding = True
        elif token.kind != "ident":
            binding = False
        elif binding:
            local.add(token.value)
        elif token.value.partition(".")[0] not in local:
            target = _reference(token.value, names, ns)
            if target and target != unit.name:
                refs.add(target)
    return refs


def check_cohesion(out: Emitter, rows: list[dict]) -> dict:
    named = [u for u in out.program.units if not u.name.startswith("<")]
    lookup = {u.name for u in named}
    graph: Graph = {u.name: set() for u in named}
    links = 0
    for unit, row in zip(out.program.units, rows, strict=True):
        refs = _references(unit, lookup)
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
    groups = list(_components(graph))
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


def _module_lookup(files: list[dict]) -> dict[str, str]:
    candidates: dict[str, set[str]] = defaultdict(set)
    for f in files:
        if not f["units"]:
            continue
        parts = f["path"].removesuffix(".lean").split("/")
        candidates[".".join(parts)].add(f["path"])
        if len(parts) > 1 and parts[0] in {"src", "lib"}:
            candidates[".".join(parts[1:])].add(f["path"])
    return {k: next(iter(v)) for k, v in candidates.items() if len(v) == 1}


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


def module_graph(files: list[dict], findings: list[dict], ignore: tuple[str, ...]) -> dict:
    lookup = _module_lookup(files)
    edges: Graph = {}
    locations = {}
    for f in files:
        path = f["path"]
        edges[path] = set()
        if not f["units"]:
            continue
        for imp in f["imports"]:
            if target := lookup.get(imp["name"]):
                edges[path].add(target)
                locations[path, target] = imp
        f["local_imports"] = sorted(edges[path])
    cycles = []
    for group in _components(edges):
        first = min(group)
        if len(group) == 1 and first not in edges[first]:
            continue
        cycles.append(sorted(group))
        if "COH001" not in ignore:
            for src in sorted(group):
                dst = min(group & edges[src])
                findings.append(_cycle(src, locations[src, dst], group))
    return {"local_edges": sum(map(len, edges.values())), "cycle_groups": cycles}
