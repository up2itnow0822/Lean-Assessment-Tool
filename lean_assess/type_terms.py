"""Inspect the type of a declaration without interpreting its implementation."""

from __future__ import annotations

from collections.abc import Iterator

from .lexer import CLOSE, OPEN
from .model import Token
from .names import Declaration, TypeParameter, canonical
from .syntax import LOCAL_BINDINGS

ARROWS = {"→", "->"}
LOW_PRECEDENCE = LOCAL_BINDINGS | {"fun", "λ", "if", "match", "Σ", "Σ'"}


def matching_pairs(tokens: list[Token]) -> dict[int, int]:
    stack, matches = [], {}
    for i, t in enumerate(tokens):
        if t.value in OPEN:
            stack.append(i)
        elif stack and t.value in CLOSE:
            matches[stack.pop()] = i
    return matches


def value_range(
    tokens: list[Token],
    pairs: dict[int, int],
    first: int,
    end: int,
    targets: set[str],
    data: set[int] | None = None,
) -> tuple[int, int]:
    """Peel only groups, type ascriptions and exact steps that span the whole value."""
    while end - first > 2:
        if tokens[first].value == "(" and pairs.get(first) == end - 1:
            first, end = first + 1, end - 1
        elif tokens[end - 2].value == ":" and tokens[end - 1].value in targets:
            end -= 2
        elif tokens[first].value == "by" and tokens[first + 1].value == "exact":
            if data is not None:
                data.add(first)
            first += 2
        else:
            break
    return first, end


def _outer(tokens: list[Token], pairs: dict[int, int], start: int, end: int) -> list[int]:
    indices = []
    while start < end:
        indices.append(start)
        start = pairs.get(start, start) + 1
    return indices


def _result_step(tokens: list[Token], indices: list[int], start: int) -> tuple[list[int], int]:
    cut = start
    binder = False
    for j, i in enumerate(indices):
        value = tokens[i].value
        if value in LOW_PRECEDENCE and not binder:
            # The rest belongs to a low-precedence term. A bounds test in a
            # GetElem argument, for example, does not classify the instance.
            indices = indices[: j + 1]
            break
        if value in {"∀", "forall"}:
            binder = True
        elif binder and value == ",":
            binder, cut = False, i + 1
        elif not binder and value in ARROWS:
            cut = i + 1
    return indices, cut


def _result_indices(tokens: list[Token]) -> tuple[list[int], int]:
    """Peel outer grouping and take the result after arrows and universal binders."""
    pairs = matching_pairs(tokens)
    start, end = 0, len(tokens)
    while start < end:
        if tokens[start].value == "(" and pairs.get(start) == end - 1:
            start, end = start + 1, end - 1
            continue
        indices = _outer(tokens, pairs, start, end)
        indices, cut = _result_step(tokens, indices, start)
        if cut == start:
            return indices, end
        start = cut
    return [], 0


def codomain(tokens: list[Token]) -> list[str]:
    indices, _ = _result_indices(tokens)
    return [tokens[i].value for i in indices]


def _branches(tokens: list[Token]) -> tuple[list[Token], list[Token]] | None:
    nesting = 0
    first = 0
    for i in _outer(tokens, matching_pairs(tokens), 0, len(tokens)):
        word = tokens[i].value
        if word == "if":
            nesting += 1
        elif word == "then" and nesting == 1:
            first = i + 1
        elif word == "else":
            nesting -= 1
            if not nesting and first:
                return tokens[first:i], tokens[i + 1 :]
    return None


def _match_results(tokens: list[Token]) -> list[list[Token]]:
    """Collect branch results. Several patterns can share one right-hand side."""
    first = None
    arms = []
    for i in _outer(tokens, matching_pairs(tokens), 0, len(tokens)):
        if tokens[i].value == "|":
            if first is not None:
                arms.append(tokens[first:i])
            first = None
        elif tokens[i].value == "=>" and first is None:
            first = i + 1
    if first is not None:
        arms.append(tokens[first:])
    return arms


def result_forms(tokens: list[Token], depth: int = 0) -> Iterator[tuple[list[Token], list[str]]]:
    """Inspect result arms independently, keeping conditions and pattern syntax out."""
    indices, end = _result_indices(tokens)
    tail = [tokens[i].value for i in indices]
    section = tokens[indices[0] : end] if indices else []
    if depth < 16 and tail in (["if"], ["match"]):
        arms = _branches(section) if tail == ["if"] else _match_results(section)
        if arms:
            for arm in arms:
                yield from result_forms(arm, depth + 1)
            return
    yield section, tail


def is_predicate_type(typ: list[Token]) -> bool:
    return all(tail == ["Prop"] or tail[:2] == ["Prop", "extends"] for _, tail in result_forms(typ))


def _bindings(group: list[Token]) -> Iterator[tuple[str, list[Token]]]:
    """Read shared explicit types, ignoring an optional default expression."""
    for i, token in enumerate(group):
        if token.value == ":":
            typ = group[i + 1 :]
            for j in _outer(typ, matching_pairs(typ), 0, len(typ)):
                if typ[j].value == ":=":
                    typ = typ[:j]
                    break
            for name in group[:i]:
                yield name.value, typ
            return
        if token.kind != "ident":
            return


def typed_binders(tokens: list[Token]) -> Iterator[tuple[str, list[Token]]]:
    """Keep outer binders only. A predicate inside a parameter type is not in scope."""
    pairs = matching_pairs(tokens)
    i = 0
    while i < len(tokens):
        token = tokens[i].value
        if i in pairs:
            end = pairs[i]
            if token in {"(", "{", "⦃", "["}:
                yield from _bindings(tokens[i + 1 : end])
            i = end + 1
        elif token in {"∀", "forall"} and i + 1 < len(tokens) and i + 1 not in pairs:
            j = i + 1
            while j < len(tokens) and tokens[j].value != ",":
                j = pairs.get(j, j) + 1
            yield from _bindings(tokens[i + 1 : j])
            i = j + 1
        else:
            i += 1


def _type_parameter(tokens: list[Token], name: str) -> TypeParameter | None:
    """Count simple named arguments only, retaining the distinction between f and @f."""
    pairs = matching_pairs(tokens)
    absolute = ordinary = 0
    for i in _outer(tokens, pairs, 0, len(tokens)):
        if i not in pairs or tokens[i].value not in {"(", "{", "⦃", "["}:
            continue
        visible = tokens[i].value == "("
        group = tokens[i + 1 : pairs[i]]
        arguments = list(_bindings(group))
        if not arguments:
            return None
        for label, annotation in arguments:
            if canonical(label) == name and annotation and annotation[0].value in {"Sort", "Type"}:
                return TypeParameter(name, ordinary if visible else None, absolute)
            absolute += 1
            ordinary += int(visible)
    return None


def declared_result(
    typ: list[Token], header: list[Token] | None = None, protected: bool = False
) -> Declaration:
    """A Bool value coerces to a proposition only when used as a type."""
    tails = [tail for _, tail in result_forms(typ)]
    if all(t in (["Prop"], ["Bool"]) or t[:2] == ["Prop", "extends"] for t in tails):
        return Declaration(True, protected)
    parameter = None
    if len(tails) == 1 and len(tails[0]) == 1:
        name = canonical(tails[0][0])
        if header or len(typ) > 1:
            parameter = _type_parameter((header or []) + typ, name)
    return Declaration(False, protected, parameter)


def specialized(section: list[Token], parameter: TypeParameter) -> bool:
    """Require a literal type argument in the declaration's result position."""
    explicit = section[0].value == "@"
    position = parameter.explicit_position if explicit else parameter.position
    args = section[2 if explicit else 1 :]
    pairs = matching_pairs(args)
    n = 0
    for i in _outer(args, pairs, 0, len(args)):
        end = pairs.get(i, i) + 1
        arg = args[i + 1 : end - 1] if args[i].value == "(" else args[i:end]
        if len(arg) >= 2 and arg[1].value == ":=":
            if canonical(arg[0].value) != parameter.name:
                continue
            arg = arg[2:]
        elif n != position:
            n += 1
            continue
        return len(arg) == 1 and arg[0].value in {"Bool", "Prop"}
    return False


def _let_end(tokens: list[Token], pairs: dict[int, int], start: int) -> tuple[int, int]:
    indent = tokens[0].column
    if tokens[start].line > tokens[start - 1].line:
        indent = tokens[start].column - 1
    for i in _outer(tokens, pairs, start, len(tokens)):
        if tokens[i].value == ";":
            return i, i + 1
        if i > start and tokens[i].line > tokens[i - 1].line and tokens[i].column <= indent:
            return i, i
    return len(tokens), len(tokens)


def let_parts(
    tokens: list[Token],
) -> tuple[str, list[Token], list[Token], list[Token]] | None:
    """Split a named local binding from the type that follows it."""
    if len(tokens) < 4:
        return None
    name = canonical(tokens[1].value) if tokens[1].kind == "ident" else ""
    start = 2 if name else 1
    if tokens[start].value not in {":", ":="}:
        return None
    pairs = matching_pairs(tokens)
    assign = next(
        (i for i in _outer(tokens, pairs, start, len(tokens)) if tokens[i].value == ":="), None
    )
    if assign is None or assign + 2 >= len(tokens):
        return None
    end, nxt = _let_end(tokens, pairs, assign + 1)
    if nxt >= len(tokens) or end <= assign + 1:
        return None
    return name, tokens[start + 1 : assign], tokens[assign + 1 : end], tokens[nxt:]


def hoare_triple(tokens: list[Token]) -> bool:
    """The two assertion groups in Std.Do.Triple and Std.WP.Triple enclose a program."""
    if len(tokens) < 7 or tokens[0].value != "⦃" or tokens[-1].value != "⦄":
        return False
    pairs = matching_pairs(tokens)
    first = pairs.get(0, len(tokens))
    if first < 2:
        return False
    for i in _outer(tokens, pairs, first + 1, len(tokens)):
        if tokens[i].value == "⦃":
            return i > first + 1 and i < len(tokens) - 2 and pairs.get(i) == len(tokens) - 1
    return False
