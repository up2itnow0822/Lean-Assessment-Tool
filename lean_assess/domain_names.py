"""Find local names in types without treating binder labels as references."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .case_terms import local_positions
from .identifiers import canonical, first_component
from .lexer import CLOSE
from .model import Token
from .syntax import FUN_ARROWS, LOCAL_BINDINGS, QUANTIFIERS, signature_tokens
from .tactic_names import tactic_command, tactic_head
from .type_terms import (
    ARROWS,
    conditional_arms,
    group_indices,
    let_parts,
    matching_pairs,
    typed_binders,
)

QUANTIFIED = QUANTIFIERS | {"Σ", "Σ'"}
DEPENDENT = ARROWS | {"×", "×'"}
SEPARATORS = set(CLOSE) | FUN_ARROWS | {":=", ";", "←", "<-"}
# A local binding, one parameter group and the result type each have
# their own limit. Leave room for the rest of the declaration as well.
DOMAIN_LIMIT = 256


def supported_signature(head: list[Token], result: list[Token]) -> bool:
    """Use the same bounds when computing inputs and excluding evidence."""
    size = len(head) + len(result)
    if size <= DOMAIN_LIMIT:
        return True
    if size > 2 * DOMAIN_LIMIT or len(result) > DOMAIN_LIMIT:
        return False
    pairs = matching_pairs(head)
    first = 0
    while first < len(head):
        end = pairs.get(first, first) + 1
        if end - first > DOMAIN_LIMIT:
            return False
        first = end
    return True


def label(tokens: list[Token], i: int) -> bool:
    """A goal tag, field label or quoted name is not a variable use."""
    before = tokens[i - 1].value if i else ""
    if before in {".", "`"} or tactic_command(tokens, i):
        return True
    if before in {"case", "case'"}:
        return tactic_head(tokens, i - 1)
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
            return tactic_head(tokens, j)
        if tokens[j].kind != "ident" and tokens[j].value != "|":
            break
    return False


def _names(t: list[Token], start: int, end: int) -> Iterator[int]:
    for i in range(start, end):
        if t[i].kind != "ident":
            break
        yield i


def _labels(tokens: list[Token], first: int, close: int) -> Iterator[int]:
    """An instance argument [C a] has no label. [x : C a] introduces x."""
    if tokens[first].value == "[" and (first + 2 >= close or tokens[first + 2].value != ":"):
        return
    yield from _names(tokens, first + 1, close)


def parameter_ranges(
    tokens: list[Token],
    pairs: dict[int, int],
    first: int,
    end: int,
    *,
    quantified: bool = False,
) -> Iterator[tuple[int, int]]:
    """Yield each parameter label and the first token that can refer to it."""
    if first + 1 < end and tokens[first].value == "." and first + 1 in pairs:
        first = pairs[first + 1] + 1  # universe arguments
    while first < end:
        word = tokens[first].value
        if first in pairs and word in {"(", "{", "⦃", "["}:
            close = pairs[first]
            if close >= end:
                break
            for label_index in _labels(tokens, first, close):
                yield label_index, close + 1
            first = close + 1
        elif tokens[first].kind == "ident" and word not in {"extends", "where", "deriving"}:
            yield first, end + 1 if quantified else first + 1
            first += 1
        else:
            break


def _separator(
    t: list[Token], pairs: dict[int, int], start: int, delimiters: frozenset[str]
) -> int | None:
    end = min(len(t), start + DOMAIN_LIMIT)
    i = start
    while i < end:
        if t[i].value in delimiters:
            return i
        if t[i].value in SEPARATORS:
            break
        i = pairs.get(i, i) + 1
    return None


def _quantified(t: list[Token], pairs: dict[int, int], i: int) -> Iterator[tuple[int, int]]:
    first = i + 1
    if first < len(t) and t[first].value == "!":
        first += 1
    delim = FUN_ARROWS if t[i].value in {"fun", "λ"} else frozenset({","})
    end = _separator(t, pairs, first, delim)
    if end is not None:
        for k, visible in parameter_ranges(t, pairs, first, end, quantified=True):
            yield k, end + 1 if visible == end else visible


def _dependent(t: list[Token], pairs: dict[int, int], i: int) -> Iterator[tuple[int, int]]:
    end = pairs[i]
    if end + 1 < len(t) and t[end + 1].value in DEPENDENT:
        names = list(_names(t, i + 1, end))
        if i + 1 + len(names) < end and t[i + 1 + len(names)].value == ":":
            for k in names:
                yield k, end + 2
    if t[i].value == "{" and end > i + 3:
        for j in range(i + 2, min(i + DOMAIN_LIMIT, end - 1)):
            if t[j].value == t[j + 1].value == "/":
                for k in _names(t, i + 1, j):
                    yield k, j + 2
                break


def _type_lets(t: list[Token], start: int, fields: dict[int, int]) -> dict[int, int]:
    """Map each local type definition to its continuation.

    In a body, ordinary lets use expression layout. A written type
    ends at its value assignment or at the end of its record field.
    """
    bodies: dict[int, int] = {}
    typed_end = 0
    for i in range(start, len(t)):
        if i in fields:
            typed_end = fields[i]
        if t[i].value not in LOCAL_BINDINGS:
            continue
        end = min(i + DOMAIN_LIMIT, typed_end) if i < typed_end else i + DOMAIN_LIMIT
        section = t[i:end]
        if start and i >= typed_end:
            if t[i - 1].value not in ARROWS | {":"}:
                continue
            pos = next((j for j, word in signature_tokens(section, 0) if word == ":="), None)
            if pos is None:
                continue
            typed_end = i + pos
            section = section[:pos]
        parts = let_parts(section)
        if parts:
            bodies[i] = i + len(section) - len(parts[-1])
    return bodies


def _ends(
    t: list[Token], pairs: dict[int, int], bodies: dict[int, int], boundaries: set[int]
) -> list[int]:
    """A nested let's assignment and separator both belong to the type."""
    stops = [len(t)] * (len(t) + 1)
    for i in range(len(t) - 1, -1, -1):
        nxt = pairs.get(i, i) + 1
        if i in bodies:
            stops[i] = stops[bodies[i]]
        elif t[i].value in SEPARATORS:
            stops[i] = i
        else:
            stops[i] = nxt if nxt in boundaries else stops[nxt]
    return stops


class TypeScopes(NamedTuple):
    """One lexical boundary for links, inferred types and direct calls."""

    bodies: dict[int, int]
    ends: list[int]

    @classmethod
    def read(
        cls, tokens: list[Token], pairs: dict[int, int], start: int, fields: dict[int, int]
    ) -> TypeScopes:
        bodies = _type_lets(tokens, start, fields)
        return cls(bodies, _ends(tokens, pairs, bodies, set(fields.values())))

    def continuation(self, binder: int) -> tuple[int, int] | None:
        first = self.bodies.get(binder)
        return None if first is None else (first, self.ends[first])


def _condition(t: list[Token], pairs: dict[int, int], i: int) -> Iterator[tuple[int, int]]:
    """The proof name in if h : condition is in scope in the arms only."""
    if i + 2 >= len(t) or t[i + 2].value != ":" or t[i + 1].kind != "ident":
        return
    outer = group_indices(t, pairs, i, min(len(t), i + DOMAIN_LIMIT))
    if arms := conditional_arms(t, outer):
        yield i + 1, arms[0] + 1


def _bindings(
    t: list[Token], pairs: dict[int, int], i: int, domain: bool, bodies: dict[int, int]
) -> Iterator[tuple[int, int]]:
    word = t[i].value
    if word in QUANTIFIED or (domain and word in {"fun", "λ"}):
        yield from _quantified(t, pairs, i)
    elif word == "if":
        yield from _condition(t, pairs, i)
    elif i in pairs:
        yield from _dependent(t, pairs, i)
    elif i in bodies and t[i + 1].kind == "ident":
        yield i + 1, bodies[i]


def _case_indices(t: list[Token]) -> set[int]:
    """Bound work on incomplete declarations. A subject is outside its new scope."""
    positions: set[int] = set()
    for i, token in enumerate(t):
        if token.value in LOCAL_BINDINGS | {"match", "fun", "λ"} or (
            token.value == "if" and i + 1 < len(t) and t[i + 1].value == "let"
        ):
            positions.update(local_positions(t[i : i + DOMAIN_LIMIT]))
    return {i for i, token in enumerate(t) if token.start in positions} if positions else set()


def local_indices(
    t: list[Token], pairs: dict[int, int], start: int = 0, scopes: TypeScopes | None = None
) -> set[int]:
    """Match local names and uses, including in a single nested proof type."""
    bodies, stops = scopes or TypeScopes.read(t, pairs, start, {})
    active: dict[str, int] = {}
    pending: dict[int, list[tuple[str, int]]] = {}
    local = set() if start else _case_indices(t)
    for i in range(start, len(t)):
        for name, stop in pending.pop(i, ()):
            active[name] = max(active.get(name, 0), stop)
        token = t[i]
        if token.kind == "ident" and i < active.get(first_component(canonical(token.value)), 0):
            local.add(i)
        for k, first in _bindings(t, pairs, i, start == 0, bodies):
            local.add(k)
            if first < len(t):
                pending.setdefault(first, []).append((canonical(t[k].value), stops[first]))
    return local


def free_references(t: list[Token]) -> Iterator[tuple[int, str]]:
    local = local_indices(t, matching_pairs(t))
    for i, token in enumerate(t):
        if token.kind == "ident" and i not in local and not label(t, i):
            yield i, first_component(canonical(token.value))


def mentioned(t: list[Token]) -> set[str]:
    """Free identifiers in a written domain or result type."""
    return {name for _, name in free_references(t)}


def parameter_group(tokens: list[Token]) -> list[tuple[str, list[Token]]]:
    """Read one binder group, retaining the domain of an unnamed instance."""
    fields = list(typed_binders(tokens))
    if fields:
        return fields
    if len(tokens) > 4 and tokens[1].kind == "ident" and tokens[2].value == ":=":
        return [(tokens[1].value, [])]
    if tokens[0].value == "[":
        return [("_", tokens[1:-1])]
    if all(t.kind == "ident" for t in tokens[1:-1]):
        return [(t.value, []) for t in tokens[1:-1]]
    return []


def shadows_type(head: list[Token], name: str) -> bool:
    """A parameter can reuse the name of a type without an explicit annotation."""
    pairs = matching_pairs(head)
    for i in group_indices(head, pairs, 0, len(head)):
        if head[i].kind == "ident" and canonical(head[i].value) == name:
            return True
        if i in pairs and head[i].value in {"(", "{", "⦃", "["}:
            fields = parameter_group(head[i : pairs[i] + 1])
            if any(canonical(label) == name for label, _ in fields):
                return True
    return False


class Earlier(NamedTuple):
    names: list[str]
    typ: list[Token]


class DefaultValue(NamedTuple):
    binder: int
    first: int
    end: int
    typ: list[Token]
    earlier: list[Earlier]


def _domain(head: list[Token], i: int, stop: int) -> Earlier:
    fields = parameter_group(head[i : stop + 1])
    names = [canonical(name) for name, _ in fields if name != "_"]
    return Earlier(names, fields[0][1] if fields else [])


def _default(
    group: list[Token], start: int, earlier: list[Earlier], parameters_end: int
) -> DefaultValue | None:
    """Locate a parameter initializer outside nested domains and named arguments."""
    colon = None
    for j, word in signature_tokens(group, 0):
        if word == ":" and colon is None:
            colon = j
        elif word == ":=" and j + 1 < len(group):
            # A result type can have a typed default inside a ∀.
            # An untyped (n := x) there supplies a named input instead.
            if parameters_end and start >= parameters_end and colon is None:
                return None
            typ = [] if colon is None else group[colon + 1 : j]
            return DefaultValue(group[0].start, start + j + 1, start + len(group), typ, earlier)
    return None


def default_values(
    head: list[Token], start: int = 0, parameters_end: int = 0
) -> Iterator[DefaultValue]:
    """Report defaults and the new binders since the previous initializer.

    The current parameter only enters scope after its own default. Passing
    incremental names avoids copying every earlier name for every default.
    """
    if not any(t.value == ":=" for t in head[:-1]):
        return
    pairs = matching_pairs(head)
    earlier: list[Earlier] = []
    for i in group_indices(head, pairs, start, len(head)):
        if head[i].value == ":=":
            break
        if i not in pairs:
            if head[i].kind == "ident":
                earlier.append(Earlier([canonical(head[i].value)], []))
            continue
        group = head[i + 1 : pairs[i]]
        if head[i].value == "(" and (value := _default(group, i + 1, earlier, parameters_end)):
            yield value
            earlier = []
        earlier.append(_domain(head, i, pairs[i]))


def default_names(head: list[Token]) -> set[str]:
    """A default beginning with 'by' is syntax to run at the call site."""
    bound: set[str] = set()
    names: set[str] = set()
    for value in default_values(head):
        bound.update(name for binder in value.earlier for name in binder.names)
        if head[value.first].value != "by":
            names.update(mentioned(head[value.first : value.end]) - bound)
    return names


def _without_quantifier(typ: list[Token]) -> tuple[set[str], list[Token]]:
    """In ∀ y : Nat, x < y + bound, the variable y is already bound."""
    if not typ or typ[0].value not in QUANTIFIERS:
        return set(), typ
    end = next((i for i, t in enumerate(typ) if t.value in {":", ","}), 0)
    if end <= 1 or any(t.kind != "ident" for t in typ[1:end]):
        return set(), []
    return {t.value for t in typ[1:end]}, typ[end + 1 :]


def _pair_labels(typ: list[Token], pairs: dict[int, int]) -> Iterator[str]:
    """A dependent pair (a : α) × β a binds its own a."""
    for i, close in pairs.items():
        if close + 1 < len(typ) and typ[close + 1].value in ARROWS | {"×", "×'"}:
            yield from (name for name, _ in typed_binders(typ[i : close + 1]))


def _named_use(typ: list[Token], i: int) -> bool:
    """A named argument such as (α := Nat) does not introduce a new implicit α."""
    return typ[i].kind == "ident" and not label(typ, i) and not _applied(typ, i)


def _applied(typ: list[Token], i: int) -> bool:
    """An unknown function applied to another term is not an unbound letter."""
    if i and typ[i - 1].value == "~" and typ[i - 1].end == typ[i].start:
        return True
    if i and typ[i - 1].value not in ARROWS | {"(", "×", "×'", ",", "=", "≠", "∈", "⊕"}:
        return False
    if i + 1 == len(typ):
        return False
    arg = typ[i + 1]
    return arg.kind in {"ident", "number"} or arg.value == "("


def _branch_locals(typ: list[Token], pairs: dict[int, int]) -> set[int]:
    return local_indices(typ, pairs) if any(t.value in {"if", "match"} for t in typ) else set()


def automatic_names(typ: list[Token]) -> Iterator[str]:
    """Find possible free names in a type, including Fin n and x < n."""
    bound, typ = _without_quantifier(typ)
    if any(t.value in QUANTIFIERS | LOCAL_BINDINGS | {"fun", "λ", "by", "{"} for t in typ):
        return
    # Universe expressions in Type (max u v) do not add term arguments.
    pairs = matching_pairs(typ)
    bound.update(_pair_labels(typ, pairs))
    local = _branch_locals(typ, pairs)
    skip = 0
    for i, token in enumerate(typ):
        if i < skip or i in local:
            continue
        if i and typ[i - 1].value in {".", "Type", "Sort"}:
            skip = pairs.get(i, i) + 1
        elif token.value not in bound and _named_use(typ, i):
            yield token.value
