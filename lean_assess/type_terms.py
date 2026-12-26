"""Inspect the type of a declaration without interpreting its implementation."""

from __future__ import annotations

from collections.abc import Collection, Iterator

from .identifiers import canonical
from .lexer import CLOSE, OPEN
from .model import Token
from .sequence_literals import opener
from .syntax import EXISTENTIALS, FUN_ARROWS, LOCAL_BINDINGS, outer_indices, signature_tokens

ARROWS = {"→", "->"}
# The product in `A ≃ B × C` is an argument of the equivalence.
# A distinct operator can also take the product as its left input.
OUTER_TYPE_OPERATORS = {"↪", "≃", "≅", "↣", "⟶", "⊕", "⇾", "≅ₗ", "↠", "⇀", "≃ₗ"}
LOW_PRECEDENCE = LOCAL_BINDINGS | {"fun", "λ", "if", "match", "Σ", "Σ'"}


def matching_pairs(tokens: list[Token]) -> dict[int, int]:
    stack, matches = [], {}
    for i, t in enumerate(tokens):
        if t.value in OPEN:
            stack.append(i)
        elif stack and t.value in CLOSE:
            matches[stack.pop()] = i
    return matches


def group_span(tokens: list[Token], pairs: dict[int, int], i: int, end: int) -> tuple[int, int]:
    """Peel complete parentheses without losing the original token positions."""
    while i < end and tokens[i].value == "(" and pairs.get(i) == end - 1:
        i, end = i + 1, end - 1
    return i, end


def ungroup(tokens: list[Token]) -> list[Token]:
    """Peel complete outer parentheses without splitting a type or application."""
    if not tokens or tokens[0].value != "(":
        return tokens
    i, end = group_span(tokens, matching_pairs(tokens), 0, len(tokens))
    return tokens[i:end]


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


def group_indices(tokens: list[Token], pairs: dict[int, int], start: int, end: int) -> list[int]:
    indices = []
    while start < end:
        indices.append(start)
        start = pairs.get(start, start) + 1
    return indices


def arrow_domains(typ: list[Token]) -> list[list[Token]]:
    """Split a right-associative type, keeping domains and ∀ binders intact."""
    pairs = matching_pairs(typ)
    fields = []
    first, end = 0, len(typ)
    while first < end:
        if typ[first].value == "(" and pairs.get(first) == end - 1:
            first += 1
            end -= 1
            continue
        separator = {","} if typ[first].value in {"∀", "forall"} else ARROWS
        i = first
        while i < end and typ[i].value not in separator:
            i = pairs.get(i, i) + 1
        if i == first or i + 1 == end:
            return []
        if i == end:
            break
        fields.append(typ[first:i])
        first = i + 1
    return fields


def _last_comma(tokens: list[Token], indices: list[int]) -> int:
    """Only an outer comma can separate a binder from its body."""
    return next((i for i in reversed(indices) if tokens[i].value == ","), -1)


def _result_step(
    tokens: list[Token], indices: list[int], start: int, operators: frozenset[int]
) -> tuple[list[int], int]:
    cut = start
    binder = False
    comma = _last_comma(tokens, indices)
    for j, i in enumerate(indices):
        value = tokens[i].value
        quantifier = value in EXISTENTIALS and i < comma and tokens[i].start not in operators
        if (value in LOW_PRECEDENCE or quantifier) and not binder:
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


def existential(section: list[Token]) -> bool:
    """Init.NotationExtra takes both a nonempty binder and a body."""
    separator = next((i for i in outer_indices(section) if section[i].value == ","), 0)
    return 1 < separator < len(section) - 1


def _result_indices(
    tokens: list[Token], operators: frozenset[int] = frozenset()
) -> tuple[list[int], int]:
    """Peel outer grouping and take the result after arrows and universal binders."""
    pairs = matching_pairs(tokens)
    start, end = 0, len(tokens)
    while start < end:
        if tokens[start].value == "(" and pairs.get(start) == end - 1:
            start, end = start + 1, end - 1
            continue
        indices = group_indices(tokens, pairs, start, end)
        indices, cut = _result_step(tokens, indices, start, operators)
        if cut == start:
            return indices, end
        start = cut
    return [], 0


def result_heads(tokens: list[Token]) -> list[Token]:
    """Retain Lean identifier categories in the outermost part of a result type."""
    return [tokens[i] for i in _result_indices(tokens)[0]]


def codomain(tokens: list[Token]) -> list[str]:
    return [t.value for t in result_heads(tokens)]


def conditional_arms(tokens: list[Token], outer: list[int]) -> tuple[int, int] | None:
    """Return the then and else belonging to the outer condition, including else if."""
    nesting = 0
    first = 0
    for i in outer:
        word = tokens[i].value
        if word in {"if", "bif"}:
            nesting += 1
        elif word == "then" and nesting == 1:
            first = i + 1
        elif word == "else":
            nesting -= 1
            if not nesting and first:
                return first - 1, i
    return None


def _branches(tokens: list[Token]) -> tuple[list[Token], list[Token]] | None:
    outer = group_indices(tokens, matching_pairs(tokens), 0, len(tokens))
    if arms := conditional_arms(tokens, outer):
        first, last = arms
        return tokens[first + 1 : last], tokens[last + 1 :]
    return None


def match_results(tokens: list[Token]) -> list[list[Token]]:
    """Collect branch results. Several patterns can share one right-hand side."""
    first = None
    arms = []
    for i in group_indices(tokens, matching_pairs(tokens), 0, len(tokens)):
        if tokens[i].value == "|":
            if first is not None:
                arms.append(tokens[first:i])
            first = None
        elif tokens[i].value == "=>" and first is None:
            first = i + 1
    if first is not None:
        arms.append(tokens[first:])
    return arms


def result_forms(
    tokens: list[Token], depth: int = 0, operators: frozenset[int] = frozenset()
) -> Iterator[tuple[list[Token], list[str]]]:
    """Inspect result arms independently, keeping conditions and pattern syntax out."""
    indices, end = _result_indices(tokens, operators)
    tail = [tokens[i].value for i in indices]
    section = tokens[indices[0] : end] if indices else []
    if depth < 16 and tail in (["if"], ["match"]):
        arms = _branches(section) if tail == ["if"] else match_results(section)
        if arms:
            for arm in arms:
                yield from result_forms(arm, depth + 1, operators)
            return
    yield section, tail


def known_result(tokens: list[Token], types: Collection[str]) -> bool:
    """Require every branch to return a known type. A direct local alias
    has the same result as its initializer.
    """
    for section, result in result_forms(tokens):
        if value := returned_binding(section):
            result = codomain(value)
        if not result or result[0] not in types:
            return False
    return True


def proposition_sort(words: list[str]) -> bool:
    """Sort 0 and Prop are the same sort. Sort 1 is Type."""
    return words in (["Prop"], ["Sort", "0"]) or words[:2] == ["Prop", "extends"]


def is_predicate_type(typ: list[Token]) -> bool:
    return all(proposition_sort(tail) for _, tail in result_forms(typ))


def _bindings(group: list[Token]) -> Iterator[tuple[str, list[Token]]]:
    """Read shared explicit types, ignoring an optional default expression."""
    for i, token in enumerate(group):
        if token.value == ":":
            typ = group[i + 1 :]
            for j, word in signature_tokens(typ, 0):
                if word == ":=":
                    typ = typ[:j]
                    break
            for name in group[:i]:
                yield name.value, typ
            return
        if token.kind != "ident":
            return


def _bare_end(tokens: list[Token], i: int) -> int:
    """Only a lambda's final bare group can share an explicit type."""
    while i < len(tokens) and tokens[i].kind == "ident":
        i += 1
    return len(tokens) if i < len(tokens) and tokens[i].value == ":" else i


def typed_binders(tokens: list[Token], *, bare: bool = False) -> Iterator[tuple[str, list[Token]]]:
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
        elif bare and tokens[i].kind == "ident":
            end = _bare_end(tokens, i)
            yield from _bindings(tokens[i:end])
            i = end
        elif token in {"∀", "forall"} and i + 1 < len(tokens) and i + 1 not in pairs:
            j = i + 1
            while j < len(tokens) and tokens[j].value != ",":
                j = pairs.get(j, j) + 1
            yield from _bindings(tokens[i + 1 : j])
            i = j + 1
        else:
            i += 1


def atoms(term: list[Token]) -> list[list[Token]]:
    """Keep array and vector prefixes with their literals. An index follows a value."""
    pairs = matching_pairs(term)
    result: list[list[Token]] = []
    for i in group_indices(term, pairs, 0, len(term)):
        start = i
        if i and opener(term, i - 1) == i:
            result.pop()
            start -= 1
        result.append(term[start : pairs.get(i, i) + 1])
    return result


def let_end(tokens: list[Token], pairs: dict[int, int], start: int) -> tuple[int, int]:
    indent = tokens[0].column
    if tokens[start].line > tokens[start - 1].line:
        indent = tokens[start].column - 1
    nested = 0
    for i in group_indices(tokens, pairs, start, len(tokens)):
        if tokens[i].value == ";":
            if not nested:
                return i, i + 1
            nested -= 1
        elif tokens[i].value in LOCAL_BINDINGS:
            nested += 1
        if i > start and tokens[i].line > tokens[i - 1].line and tokens[i].column <= indent:
            return i, i
    return len(tokens), len(tokens)


def _after_parameters(tokens: list[Token], pairs: dict[int, int], start: int) -> int:
    # Lean accepts mixed groups, including a bare parameter in `let f v := ...`.
    while start < len(tokens):
        if start in pairs and tokens[start].value in {"(", "{", "⦃", "["}:
            start = pairs[start] + 1
        elif tokens[start].kind == "ident":
            start += 1
        else:
            break
    return start


Binding = tuple[str, list[Token], list[Token], list[Token], list[Token]]


def let_parts(tokens: list[Token]) -> Binding | None:
    """Return the local name, parameters, annotation, definition and enclosing result."""
    if len(tokens) < 4:
        return None
    name = canonical(tokens[1].value) if tokens[1].kind == "ident" else ""
    binder = 2 if name else 1
    pairs = matching_pairs(tokens)
    start = _after_parameters(tokens, pairs, binder)
    if start >= len(tokens) or tokens[start].value not in {":", ":="}:
        return None
    assign = next(
        (i for i, word in signature_tokens(tokens, start) if word == ":="),
        None,
    )
    if assign is None or assign + 2 >= len(tokens):
        return None
    end, nxt = let_end(tokens, pairs, assign + 1)
    if nxt >= len(tokens) or end <= assign + 1:
        return None
    return (
        name,
        tokens[binder:start],
        tokens[start + 1 : assign],
        tokens[assign + 1 : end],
        tokens[nxt:],
    )


def local_binding(tokens: list[Token]) -> Binding | None:
    """Recognize a short let or have expression, including a parenthesized one."""
    if len(tokens) > 96:
        return None
    term = ungroup(tokens)
    if not term or term[0].value not in LOCAL_BINDINGS:
        return None
    return let_parts(term)


def returned_binding(tokens: list[Token]) -> list[Token]:
    """Return the initializer of `let x := val; x` or `have x := val; x`."""
    if not tokens or tokens[0].value not in LOCAL_BINDINGS:
        return []
    parts = let_parts(tokens)
    if not parts:
        return []
    name, params, _, value, result = parts
    result = ungroup(result)
    if not name or params or len(result) != 1 or canonical(result[0].value) != name:
        return []
    return value


def hoare_triple(tokens: list[Token]) -> bool:
    """The two assertion groups in Std.Do.Triple and Std.WP.Triple enclose a program."""
    if len(tokens) < 7 or tokens[0].value != "⦃" or tokens[-1].value != "⦄":
        return False
    pairs = matching_pairs(tokens)
    first = pairs.get(0, len(tokens))
    if first < 2:
        return False
    for i in group_indices(tokens, pairs, first + 1, len(tokens)):
        if tokens[i].value == "⦃":
            return i > first + 1 and i < len(tokens) - 2 and pairs.get(i) == len(tokens) - 1
    return False


def lambda_arrow(head: list[Token]) -> int | None:
    """Look through typed binders, stopping before equations and later terms."""
    for i in outer_indices(head):
        if head[i].value in FUN_ARROWS:
            return i
        if head[i].value in {"|", ";"}:
            break
    return None


def projection_name(tokens: list[Token]) -> str:
    """Join a bounded, contiguous projection such as row.1.active."""
    first = tokens[0].value
    # A dot before a brace starts explicit universe arguments, as in id.{1}.
    if (
        len(tokens) < 3
        or tokens[1].value != "."
        or tokens[0].kind != "ident"
        or tokens[2].kind != "number"
    ):
        return canonical(first)
    parts = [first]
    for i in range(1, min(len(tokens), 20)):
        t = tokens[i]
        if t.start != tokens[i - 1].end or (t.value != "." and t.kind not in {"ident", "number"}):
            break
        parts.append(t.value)
    return canonical("".join(parts).removesuffix("."))


def subtype_carrier(t: list[Token]) -> list[Token] | None:
    """A missing annotation leaves the carrier unknown but still supplies a property."""
    if not t or t[0].value != "{" or (pairs := matching_pairs(t)).get(0) != len(t) - 1:
        return None
    for i in group_indices(t, pairs, 1, len(t) - 1):
        if t[i].value == "/" and t[i + 1].value == "/" and t[i].end == t[i + 1].start:
            return t[3:i] if i > 3 and t[2].value == ":" else []
    return None


CONTAINERS = {"List", "Array", "Option", "Vector", "Subarray"}


def element_type(typ: list[Token], owner: str) -> list[Token]:
    if not 2 <= len(typ) <= 96:
        return []
    name = typ[0].value.removeprefix("_root_.")
    if name not in CONTAINERS or owner != "_root_." + name:
        return []
    end = matching_pairs(typ).get(1, 1)
    # Only Vector has another argument after its element type.
    if (name == "Vector") != (end + 1 < len(typ)):
        return []
    return ungroup(typ[1 : end + 1])
