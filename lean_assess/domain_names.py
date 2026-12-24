"""Find local names in types without treating binder labels as references."""

from __future__ import annotations

from collections.abc import Iterator

from .identifiers import canonical, first_component
from .lexer import CLOSE
from .model import Token
from .syntax import LOCAL_BINDINGS, signature_tokens
from .type_terms import ARROWS, group_indices, let_parts, matching_pairs

QUANTIFIED = {"∀", "forall", "∃", "Σ", "Σ'"}
DEPENDENT = ARROWS | {"×", "×'"}
SEPARATORS = set(CLOSE) | {":=", ";", "=>", "←", "<-"}
LIMIT = 192


def label(tokens: list[Token], i: int) -> bool:
    """A goal tag, field label or quoted name is not a variable use."""
    before = tokens[i - 1].value if i else ""
    if before in {".", "`", "case", "case'"}:
        return True
    if before == "?" and tokens[i - 1].end == tokens[i].start:
        return True
    if before == "|":
        return _case_tag(tokens, i)
    if i + 1 == len(tokens) or tokens[i + 1].value != ":=":
        return False
    if before in {"(", "{", ",", "with", "where"}:
        return True
    return i > 0 and tokens[i - 1].line < tokens[i].line


def _case_tag(tokens: list[Token], i: int) -> bool:
    """Allow 'case first | second => …' as well as an ordinary match arm."""
    for j in range(i - 2, max(-1, i - 97), -1):
        if tokens[j].value in {"case", "case'"}:
            return True
        if tokens[j].kind != "ident" and tokens[j].value != "|":
            break
    return False


def _names(t: list[Token], start: int, end: int) -> Iterator[int]:
    for i in range(start, end):
        if t[i].kind != "ident":
            break
        yield i


def _ranges(
    t: list[Token], pairs: dict[int, int], start: int, end: int
) -> Iterator[tuple[int, int]]:
    """A binder is in scope only after its own domain has been read."""
    i = start
    while i < end:
        if i in pairs and t[i].value in {"(", "{", "⦃", "["}:
            close = pairs[i]
            for k in _names(t, i + 1, close):
                yield k, close + 1
            i = close + 1
        elif t[i].kind == "ident":
            yield i, end + 1
            i += 1
        else:
            break


def _separator(t: list[Token], pairs: dict[int, int], start: int, delim: str) -> int | None:
    end = min(len(t), start + LIMIT)
    i = start
    while i < end:
        if t[i].value == delim:
            return i
        if t[i].value in SEPARATORS:
            break
        i = pairs.get(i, i) + 1
    return None


def _quantified(t: list[Token], pairs: dict[int, int], i: int) -> Iterator[tuple[int, int]]:
    first = i + 1
    if first < len(t) and t[first].value == "!":
        first += 1
    delim = "=>" if t[i].value in {"fun", "λ"} else ","
    end = _separator(t, pairs, first, delim)
    if end is not None:
        for k, visible in _ranges(t, pairs, first, end):
            yield k, end + 1 if visible == end else visible


def _dependent(t: list[Token], pairs: dict[int, int], i: int) -> Iterator[tuple[int, int]]:
    end = pairs[i]
    if end + 1 < len(t) and t[end + 1].value in DEPENDENT:
        names = list(_names(t, i + 1, end))
        if i + 1 + len(names) < end and t[i + 1 + len(names)].value == ":":
            for k in names:
                yield k, end + 2
    if t[i].value == "{" and end > i + 3:
        for j in range(i + 2, min(i + LIMIT, end - 1)):
            if t[j].value == t[j + 1].value == "/":
                for k in _names(t, i + 1, j):
                    yield k, j + 2
                break


def _ends(t: list[Token], pairs: dict[int, int]) -> list[int]:
    """Find each group's nearest type boundary in one reverse traversal."""
    stops = [len(t)] * (len(t) + 1)
    for i in range(len(t) - 1, -1, -1):
        stops[i] = i if t[i].value in SEPARATORS else stops[pairs.get(i, i) + 1]
    return stops


def _bindings(
    t: list[Token], pairs: dict[int, int], i: int, domain: bool
) -> Iterator[tuple[int, int]]:
    word = t[i].value
    if word in QUANTIFIED or (domain and word in {"fun", "λ"}):
        yield from _quantified(t, pairs, i)
    elif i in pairs:
        yield from _dependent(t, pairs, i)
    elif domain and word in LOCAL_BINDINGS:
        section = t[i : i + LIMIT]
        parts = let_parts(section)
        if parts and parts[0]:
            yield i + 1, i + len(section) - len(parts[-1])


def local_indices(t: list[Token], pairs: dict[int, int], start: int = 0) -> set[int]:
    """Match local names and uses, including in a single nested proof type."""
    stops = _ends(t, pairs)
    active: dict[str, int] = {}
    pending: dict[int, list[tuple[str, int]]] = {}
    local = set()
    for i in range(start, len(t)):
        for name, stop in pending.pop(i, ()):
            active[name] = max(active.get(name, 0), stop)
        token = t[i]
        if token.kind == "ident" and i < active.get(first_component(canonical(token.value)), 0):
            local.add(i)
        for k, first in _bindings(t, pairs, i, start == 0):
            local.add(k)
            if first < len(t):
                pending.setdefault(first, []).append((canonical(t[k].value), stops[first]))
    return local


def _references(t: list[Token]) -> Iterator[tuple[int, str]]:
    local = local_indices(t, matching_pairs(t))
    for i, token in enumerate(t):
        if token.kind == "ident" and i not in local and not label(t, i):
            yield i, first_component(canonical(token.value))


def mentioned(t: list[Token]) -> set[str]:
    """Free identifiers in a written domain or result type."""
    return {name for _, name in _references(t)}


def _default_value(group: list[Token], capture: bool) -> Iterator[tuple[int, str]]:
    """Return the references in a parameter's default at their group offsets."""
    start = next((j + 1 for j, v in signature_tokens(group, 0) if v == ":="), len(group))
    if start < len(group) and (not capture or group[start].value != "by"):
        for j, name in _references(group[start:]):
            yield start + j, name


def default_references(head: list[Token], *, capture: bool = False) -> Iterator[tuple[int, str]]:
    """Only earlier parameters can shadow names in a default value.

    Lean stores a default beginning with 'by' as syntax to run at the
    call site. It does not capture the current section's parameters.
    """
    if not any(t.value == ":=" for t in head):
        return
    pairs = matching_pairs(head)
    bound: set[str] = set()
    for i in group_indices(head, pairs, 0, len(head)):
        if i not in pairs:
            if head[i].kind == "ident":
                bound.add(canonical(head[i].value))
            continue
        group = head[i + 1 : pairs[i]]
        for j, name in _default_value(group, capture):
            if name not in bound:
                yield i + 1 + j, name
        bound.update(canonical(group[j].value) for j in _names(group, 0, len(group)))


def default_names(head: list[Token]) -> set[str]:
    return {name for _, name in default_references(head, capture=True)}
