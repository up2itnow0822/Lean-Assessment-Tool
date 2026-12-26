"""Read a case together with the patterns in scope on its right-hand side."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .declaration_header import LOCAL_BINDINGS, signature_tokens
from .identifiers import canonical, first_component
from .model import CLOSE, Token
from .recursive_layout import BinderCommas
from .type_terms import (
    atoms,
    conditional_arms,
    group_indices,
    let_end,
    let_parts,
    matching_pairs,
    ungroup,
)


class Arm(NamedTuple):
    subjects: list[list[Token]]
    alternatives: list[list[list[Token]]]
    equations: list[Token]
    result: list[Token]
    annotations: tuple[list[Token], ...] = ()


def _outer(term: list[Token]) -> list[int]:
    return group_indices(term, matching_pairs(term), 0, len(term))


def separate(term: list[Token], symbol: str = ",") -> list[list[Token]]:
    first = 0
    items = []
    binders = BinderCommas()
    for i in _outer(term):
        if symbol == "," and binders.consumes(term[i]):
            continue
        if term[i].value == symbol:
            items.append(term[first:i])
            first = i + 1
    items.append(term[first:])
    return items


def _named(tokens: list[Token], equalities: list[Token]) -> list[Token]:
    """In `match h : x with` the name h denotes equality evidence in each branch."""
    if len(tokens) > 2 and tokens[0].kind == "ident" and tokens[1].value == ":":
        equalities.append(tokens[0])
        return tokens[2:]
    return tokens


def _wrapped_pattern(head: list[Token]) -> bool:
    end = matching_pairs(head).get(0, len(head))
    if head[1].value in {"⟨", ".", "{", "@"} or len(separate(head[1:end])) > 1:
        return True
    return end > 2 and head[1].kind == "ident" and first_component(head[1].value) != head[1].value


def _pattern(head: list[Token]) -> bool:
    """A bare name followed by parameters is a local function."""
    if not head or len(head) == 1 and head[0].value == "(":
        return False
    if head[0].value in {"⟨", "{", ".", "["}:
        return True
    if head[0].value == "(":
        return _wrapped_pattern(head)
    return len(head) > 1 and head[1].value == "@"


def destructured(term: list[Token]) -> Arm | None:
    """Preserve the subject's scope across a local pattern and its continuation."""
    if len(term) < 5 or term[0].value not in LOCAL_BINDINGS or not _pattern(term[1:]):
        return None
    assign = next((i for i, word in signature_tokens(term, 1) if word == ":="), None)
    if assign is None or assign + 2 >= len(term):
        return None
    end, nxt = let_end(term, matching_pairs(term), assign + 1)
    if nxt >= len(term) or end <= assign + 1:
        return None
    pattern, *types = separate(term[1:assign], ":")
    return Arm([term[assign + 1 : end]], [[pattern]], [], term[nxt:], tuple(types[:1]))


def _pattern_function(term: list[Token]) -> Arm | None:
    first = 1 + int(len(term) > 1 and term[1].value == "|")
    arrow = next((i for i in _outer(term) if term[i].value == "=>"), None)
    if arrow is None or arrow <= first or "|" in {t.value for t in term[first:]}:
        return None
    params = atoms(term[first:arrow])
    if not any(_pattern(param) for param in params):
        return None
    return _function_body(params, term[arrow + 1 :])


def _function_body(params: list[list[Token]], body: list[Token]) -> Arm:
    patterns = []
    types = []
    for param in params:
        item, *typ = separate(ungroup(param), ":")
        patterns.append(item)
        types.append(typ[0] if typ else [])
    return Arm([], [patterns], [], body, tuple(types))


def _applied(term: list[Token]) -> Arm | None:
    if len(term) < 7 or term[0].value != "(" or term[1].value not in {"fun", "λ"}:
        return None
    end = matching_pairs(term).get(0, len(term))
    if end + 1 >= len(term) or not (arm := _pattern_function(term[1:end])):
        return None
    values = atoms(term[end + 1 :])
    if len(values) != len(arm.annotations):
        return None
    return arm._replace(subjects=values)


def alternatives(term: list[Token]) -> Iterator[Arm]:
    """A let pattern and a pattern lambda each select one branch."""
    if arm := destructured(term) or _applied(term):
        yield arm
    else:
        yield from arms(term)


def let_pattern(test: list[Token]) -> bool:
    """An ordinary let with a continuation computes only the condition."""
    if not test or test[0].value != "let":
        return False
    return let_parts(test) is None and destructured(test) is None


def _conditional(term: list[Token], outer: list[int]) -> Iterator[Arm]:
    if not (bounds := conditional_arms(term, outer)):
        return
    first, last = bounds
    names: list[Token] = []
    test = term[1:first]
    if let_pattern(test):
        pair = separate(_named(test[1:], names), ":=")
        if len(pair) == 2:
            yield Arm([pair[1]], [[pair[0]]], names, term[first + 1 : last])
            yield Arm([], [], [], term[last + 1 :])
        return
    _named(test, names)
    yield Arm([], [], names, term[first + 1 : last])
    yield Arm([], [], names, term[last + 1 :])


def _bars(term: list[Token], outer: list[int], sep: int) -> Iterator[int]:
    """An ungrouped nested match owns its bars until the next aligned outer row."""
    first = None
    nested = False
    for i in outer:
        if i <= sep:
            continue
        token = term[i]
        if token.value == "|":
            if first is None:
                first = token
            if token.line > first.line and token.column <= first.column:
                nested = False
            if not nested:
                yield i
        elif token.value in {"match", "match?"}:
            nested = True


def arms(term: list[Token]) -> Iterator[Arm]:
    """Only the names on the current row can shadow an enclosing declaration."""
    if not term or term[0].value not in {"match", "if", "bif"}:
        return
    outer = _outer(term)
    if term[0].value in {"if", "bif"}:
        yield from _conditional(term, outer)
        return
    sep = next((i for i in outer if term[i].value == "with"), None)
    if sep is None:
        return
    yield from _rows(term, outer, sep)


def _rows(term: list[Token], outer: list[int], sep: int) -> Iterator[Arm]:
    names: list[Token] = []
    subjects = [_named(v, names) for v in separate(term[1:sep])]
    bars = list(_bars(term, outer, sep))
    alternatives = []
    for first, end in zip(bars, [*bars[1:], len(term)], strict=False):
        arrow = next((i for i in outer if first < i < end and term[i].value == "=>"), end)
        alternatives.append(separate(term[first + 1 : arrow]))
        if arrow < end:
            yield Arm(subjects, alternatives, names, term[arrow + 1 : end])
            alternatives = []


def pattern_parts(pattern: list[Token]) -> tuple[str, list[list[Token]]]:
    """A name introduces one value. A constructor can bind each field separately."""
    term = ungroup(pattern)
    if not term:
        return "", []
    if len(term) > 1 and term[1].value == "@":
        return "@", [term[:1], term[2:]]
    if len(term) > 1 and term[1].value in {":", ":="}:
        return "@", [term[:1] if term[1].value == ":" else term[2:]]
    if term[0].value in {"⟨", "[", "{"} and matching_pairs(term).get(0) == len(term) - 1:
        return term[0].value, separate(term[1:-1])
    if len(parts := separate(term)) > 1:
        return ",", parts
    if len(parts := separate(term, "::")) > 1:
        return "::", parts
    return _fields(term)


def _fields(term: list[Token]) -> tuple[str, list[list[Token]]]:
    first = int(term[0].value in {".", "@"})
    if len(term) <= first:
        return "", []
    pairs = matching_pairs(term)
    fields = [
        term[i : pairs.get(i, i) + 1] for i in group_indices(term, pairs, first + 1, len(term))
    ]
    prefix = "@" if term[0].value == "@" else ""
    return prefix + canonical(term[first].value), fields


def pattern_label(term: list[Token]) -> Token | None:
    if len(term) != 1 or term[0].kind != "ident":
        return None
    if term[0].value in {"_", "true", "false", "none", "rfl", "nil"}:
        return None
    return term[0]


def bound_labels(arm: Arm) -> Iterator[Token]:
    yield from arm.equations
    pending = [pat for row in arm.alternatives for pat in row]
    while pending:
        pattern = ungroup(pending.pop())
        if label := pattern_label(pattern):
            yield label
        else:
            pending.extend(pattern_parts(pattern)[1])


def local_positions(term: list[Token]) -> Iterator[int]:
    """Keep the pattern and its uses local, including when later rows reuse a name."""
    stop = next((i for i in _outer(term) if term[i].value in CLOSE), len(term))
    section = term[:stop]
    if section and section[0].value in {"fun", "λ"}:
        function = _pattern_function(section)
        choices = [function] if function else []
    else:
        choices = list(alternatives(section))
    for arm in choices:
        labels = list(bound_labels(arm))
        yield from (t.start for t in labels)
        names = {canonical(t.value) for t in labels}
        for token in arm.result:
            if token.kind == "ident" and first_component(canonical(token.value)) in names:
                yield token.start
