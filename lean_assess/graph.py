"""Iterative components in source-to-target order for imports and local cohesion."""

from collections.abc import Iterator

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


def components(edges: Graph) -> Iterator[set[str]]:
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
