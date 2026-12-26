"""Read complete local calls without evaluating Lean syntax."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from typing import NamedTuple

from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical
from .model import Token
from .type_arguments import partition_arguments
from .type_terms import atoms as atoms
from .type_terms import group_indices, lambda_arrow, matching_pairs, ungroup

DATA_OPERATORS = {"+", "-", "*", "/", "%", "^", "++", "::", ",", "&&&", "|||", "^^^", "<<<", ">>>"}


def data_result(tokens: list[Token]) -> bool:
    """A literal or a simple binary operation produces data, even without a type."""
    if not tokens or len(tokens) > 32:
        return False
    term = ungroup(tokens)
    if len(term) == 1:
        return term[0].kind in {"literal", "number"}
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    return len(outer) == 3 and term[outer[1]].value in DATA_OPERATORS


def split_at(term: list[Token], cuts: list[int]) -> Iterator[list[Token]]:
    first = 0
    for cut in cuts:
        yield term[first:cut]
        first = cut + 1
    yield term[first:]


def _boundaries(term: list[Token], outer: list[int]) -> tuple[int, int, int]:
    # A trailing lambda or tactic is a single operand. Its binders and
    # internal pipes are not positional arguments of the enclosing call.
    trailing = next(
        (i for i in outer if i and term[i].value in {"fun", "λ", "by", "do"}), len(term)
    )
    left = next((i for i in outer if i < trailing and term[i].value in {"<|", "$"}), len(term))
    right = next(
        (i for i in reversed(outer) if i < min(left, trailing) and term[i].value == "|>"), -1
    )
    return trailing, left, right


def outer_pipes(term: list[Token], pairs: dict[int, int]) -> tuple[int, int]:
    """Find the forward and reverse pipes of this call, outside all grouped operands."""
    _, left, right = _boundaries(term, group_indices(term, pairs, 0, len(term)))
    return right, left


def _explicit_operands(args: list[list[Token]]) -> list[list[Token]]:
    result = []
    start = 2 if args[0][0].value == "@" else 1
    i = 0
    while i < len(args):
        a = args[i]
        if i >= start and a[0].value == "@" and i + 1 < len(args):
            i += 1
            a = a + args[i]
        result.append(a)
        i += 1
    return result


def _joins(previous: list[Token], part: list[Token]) -> bool:
    """An adjacent index, marker or field selector belongs to the same operand."""
    end = previous[-1]
    current = part[0]
    if end.end != current.start:
        return False
    if current.value == "[":
        return end.kind != "symbol" or end.value in {")", "]", "!", "?", "⟩", "}"}
    if current.value in {"!", "?"}:
        return end.value == "]"
    if current.value == ".":
        return (
            end.kind == "ident"
            or end.value in {")", "]", "!", "?", "⟩", "}"}
            or (end.kind == "number" and len(previous) > 1 and previous[-2].value == ".")
        )
    return end.value == "." and len(previous) > 1 and current.kind in {"ident", "number"}


def operands(term: list[Token], *, head: bool = False) -> list[list[Token]]:
    """Read a[0]? as one argument while keeping a [0] as two separate ones."""
    parts = atoms(term)
    if len(parts) < 2 or not any(p[0].value in {"[", "."} for p in parts[1:]):
        return parts
    result: list[list[Token]] = []
    for part in parts:
        if len(result) > int(head) and _joins(result[-1], part):
            result[-1].extend(part)
        else:
            result.append(part)
    return result


def application_groups(term: list[Token], outer: list[int]) -> list[list[Token]]:
    """Split off the two low-precedence pipes, respecting Lean's associativity."""
    trailing, left, right = _boundaries(term, outer)
    if right == 0 or right + 1 >= left or left == len(term) - 1:
        return []
    args = operands(term[right + 1 : min(left, trailing)], head=True)
    # A non-leading @ applies to its own operand (some @f). It does
    # not supply an extra positional argument to the outer call.
    if any(len(a) == 1 and a[0].value == "@" for a in args[1:]):
        args = _explicit_operands(args)
    if trailing < left:
        args.append(term[trailing:])
    if right >= 0:
        args.append(term[:right])
    if left < len(term):
        args.append(term[left + 1 :])
    return args


def spine(term: list[Token], outer: list[int] | None = None) -> list[list[Token]]:
    """Flatten grouped callees only. Never ungroup an operand into multiple arguments."""
    if outer is None:
        outer = group_indices(term, matching_pairs(term), 0, len(term))
    args = application_groups(term, outer)
    while args and args[0][0].value == "(" and len(args[0]) > 1:
        inside = ungroup(args[0])
        if not inside or inside[0].value in {"fun", "λ"}:
            break
        outer = group_indices(inside, matching_pairs(inside), 0, len(inside))
        head = application_groups(inside, outer)
        if not head:
            return []
        args[:1] = head
    return args


def pipeline(term: list[Token], outer: list[int]) -> list[list[Token]]:
    """A forward pipe supplies an input before a trailing reverse pipe."""
    return spine(term, outer)


class Call(NamedTuple):
    name: str
    args: list[list[Token]]
    explicit: bool


def application(term: list[Token]) -> Call | None:
    """Flatten applications such as (keep price) amount, preserving argument groups."""
    term = ungroup(term)
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    parts = spine(term, outer)
    explicit = bool(parts and parts[0][0].value == "@")
    if explicit:
        parts = parts[1:]
    if not parts or parts[0][0].kind != "ident":
        return None
    return Call(canonical(parts[0][0].value), parts[1:], explicit)


def piped_lambda(term: list[Token]) -> list[Token]:
    """Read a predicate lambda with a single pipe as an ordinary application."""
    if len(term) > DOMAIN_LIMIT:
        return []
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    if sum(term[i].value in {"|>", "<|", "$"} for i in outer) != 1:
        return []
    args = pipeline(term, outer)
    if len(args) < 2:
        return []
    head = ungroup(args[0])
    if not head or head[0].value not in {"fun", "λ"}:
        return []
    return [token for part in args for token in part]


def actuals(names: list[str], args: list[list[Token]]) -> Iterator[tuple[str, list[Token]]]:
    """Claim named slots first, consuming the other values in declaration order."""
    named, positional = partition_arguments(args)
    for key in names:
        value = named.pop(key, None)
        if value is None:
            value = next(positional, None)
        if value:
            yield key, value
    for value in positional:
        yield "", value


def _group(item: list[Token], common: list[Token]) -> list[tuple[str, list[Token]]]:
    group = ungroup(item)
    split = next((i for i, t in enumerate(group) if t.value == ":"), None)
    names = group[:split]
    if not names or any(t.kind != "ident" for t in names):
        return []
    typ = group[split + 1 :] if split is not None else common
    return [(canonical(t.value), typ) for t in names]


def _parameters(head: list[Token]) -> list[tuple[str, list[Token]]]:
    """Accept explicit names, optionally grouped under one type annotation."""
    entries = []
    parts = atoms(head)
    colon = next((i for i, p in enumerate(parts) if p[0].value == ":"), None)
    common = [] if colon is None else [t for part in parts[colon + 1 :] for t in part]
    for item in parts[:colon]:
        if not (fields := _group(item, common)):
            return []
        entries.extend(fields)
    return entries


def read_binders(head: list[Token]) -> tuple[list[str], set[str]]:
    """Pair names with the parameters whose types a caller may still determine."""
    pairs = _parameters(head)
    names = [name for name, _ in pairs]
    fixed = {name for name, typ in pairs if typ and not placeholder(typ)}
    return names, fixed


def placeholder(typ: list[Token]) -> bool:
    """A written underscore, even in parentheses, leaves the type open."""
    return [t.value for t in ungroup(typ)] == ["_"]


def _arguments(
    values: list[Token], count: int, notation: Callable[[list[Token]], bool]
) -> list[list[Token]]:
    args = operands(values)
    if count == 1 and len(args) > 1 and notation(values):
        return [values]
    if len(args) < count:
        return []
    return args if atomic_arguments(args) else []


def atomic_arguments(args: list[list[Token]]) -> bool:
    """Avoid consuming an infix or a following projection as a function argument."""
    return all(len(v) != 1 or v[0].kind != "symbol" for v in args)


Inputs = list[tuple[str, list[Token], list[Token]]]


def applied_lambda(
    tokens: list[Token], notation: Callable[[list[Token]], bool]
) -> tuple[Inputs, list[Token]] | None:
    """Return an exactly applied lambda, without additional operands."""
    if (found := lambda_call(tokens, notation)) and not found[2]:
        return found[0], found[1]
    return None


def lambda_call(
    tokens: list[Token], notation: Callable[[list[Token]], bool]
) -> tuple[Inputs, list[Token], list[list[Token]]] | None:
    """Keep operands that apply to the result separate from the lambda's own arguments."""
    if len(tokens) < 7 or tokens[1].value not in {"fun", "λ"}:
        return None
    end = matching_pairs(tokens).get(0, len(tokens))
    if end < 5 or end + 1 >= len(tokens):
        return None
    arrow = lambda_arrow(tokens[2:end])
    if not arrow or arrow + 3 >= end:
        return None
    params = _parameters(tokens[2 : 2 + arrow])
    if not params:
        return None
    args = _arguments(tokens[end + 1 :], len(params), notation)
    given = list(actuals([name for name, _ in params], args[: len(params)]))
    if len(given) != len(params):
        return None
    inputs = [(name, typ, value) for (name, typ), (_, value) in zip(params, given, strict=True)]
    return inputs, tokens[3 + arrow : end], args[len(params) :]


def direct_hole(tokens: list[Token]) -> Token | None:
    """Return the site of a bare or tactic-wrapped data placeholder."""
    if not 1 <= len(tokens) <= 96:
        return None
    term = ungroup(tokens)
    if not term or term[-1].value not in {"sorry", "admit"}:
        return None
    words = [t.value for t in term[:-1]]
    return term[-1] if words in ([], ["by", "exact"], ["by"]) else None


def section_sites(term: list[Token]) -> list[Token]:
    """Each centered dot binds one input to this group. Tactic bullets bind none."""
    if not any(t.value == "·" for t in term):
        return []
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    if any(term[i].value in {"by", "do", "fun", "λ"} for i in outer):
        return []
    return [term[i] for i in outer if term[i].value == "·"]
