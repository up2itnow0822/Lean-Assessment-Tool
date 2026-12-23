"""Track simple sort parameters through ordinary, named and explicit applications."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from itertools import chain

from .identifiers import canonical
from .model import Token
from .names import Declaration, TypeParameter
from .syntax import LOCAL_BINDINGS
from .type_terms import (
    ARROWS,
    group_indices,
    let_parts,
    matching_pairs,
    proposition_sort,
    result_forms,
    typed_binders,
)


@dataclass(frozen=True, slots=True)
class Argument:
    name: str
    visible: bool
    sort: bool = False


def _group(tokens: list[Token]) -> Iterator[Argument]:
    """One binder can name several parameters with the same type."""
    visible = tokens[0].value == "("
    named = False
    for label, typ in typed_binders(tokens):
        named = True
        sort = bool(typ) and typ[0].value in {"Type", "Sort"}
        yield Argument(canonical(label), visible, sort)
    if not named:
        yield Argument("", visible)


def _parameters(header: list[Token]) -> Iterator[Argument]:
    pairs = matching_pairs(header)
    for i in group_indices(header, pairs, 0, len(header)):
        if i not in pairs or header[i].value not in {"(", "{", "⦃", "["}:
            continue
        if i and header[i - 1].value in {".", "@"}:
            continue
        yield from _group(header[i : pairs[i] + 1])


def _domains(typ: list[Token]) -> Iterator[Argument]:
    """Count unnamed arrow domains too, as in Nat → (T : Type) → T → T."""
    pairs = matching_pairs(typ)
    start = 0
    for i in group_indices(typ, pairs, 0, len(typ)):
        if typ[i].value not in ARROWS:
            continue
        if pairs.get(start) == i - 1:
            yield from _group(typ[start:i])
        else:
            yield Argument("", True)
        start = i + 1


def _type_parameter(header: list[Token], typ: list[Token], name: str) -> TypeParameter | None:
    visible = []
    every = []
    for param in chain(_parameters(header), _domains(typ)):
        if param.name == name and param.sort:
            return TypeParameter(name, tuple(visible) if param.visible else None, tuple(every))
        if len(every) >= 256:
            return None
        every.append(param.name)
        if param.visible:
            visible.append(param.name)
    return None


def _tails(typ: list[Token], depth: int = 0) -> Iterator[list[str]]:
    for section, words in result_forms(typ):
        if depth < 16 and words and words[0] in LOCAL_BINDINGS and (parts := let_parts(section)):
            if parts[0] == "Bool":
                yield []
            else:
                yield from _tails(parts[-1], depth + 1)
        else:
            yield words


def _proof_sort(words: list[str], builtin_bool: bool) -> bool:
    if proposition_sort(words) or words == ["_root_.Bool"]:
        return True
    return builtin_bool and words == ["Bool"]


def declared_result(
    typ: list[Token],
    header: list[Token] | None = None,
    protected: bool = False,
    *,
    builtin_bool: bool = True,
) -> Declaration:
    """A Bool value coerces to a proposition only when it is used as a type."""
    tails = list(_tails(typ))
    if len(tails) == 1 and len(tails[0]) == 1 and (header or len(typ) > 1):
        name = canonical(tails[0][0])
        if parameter := _type_parameter(header or [], typ, name):
            return Declaration(False, protected, parameter)
    return Declaration(all(_proof_sort(t, builtin_bool) for t in tails), protected)


def _ungroup(tokens: list[Token]) -> list[Token]:
    if not tokens or tokens[0].value != "(":
        return tokens
    pairs = matching_pairs(tokens)
    i, end = 0, len(tokens)
    while i < end and tokens[i].value == "(" and pairs.get(i) == end - 1:
        i, end = i + 1, end - 1
    return tokens[i:end]


def _arguments(args: list[Token]) -> Iterator[tuple[str, list[Token]]]:
    pairs = matching_pairs(args)
    start = 0
    if len(args) > 2 and args[0].value == "." and args[1].value == "{" and 1 in pairs:
        start = pairs[1] + 1  # explicit universe levels
    for i in group_indices(args, pairs, start, len(args)):
        end = pairs.get(i, i) + 1
        arg = _ungroup(args[i:end])
        if len(arg) >= 3 and arg[1].value == ":=":
            yield canonical(arg[0].value), _ungroup(arg[2:])
        else:
            yield "", arg


def type_argument(section: list[Token], param: TypeParameter) -> list[Token]:
    explicit = section[0].value == "@"
    previous = param.all_preceding if explicit else param.preceding
    positional = []
    named = {}
    for label, arg in _arguments(section[2 if explicit else 1 :]):
        if len(positional) + len(named) > 256:
            return []
        if label:
            if label in named:
                return []
            named[label] = arg
        else:
            positional.append(arg)
    if param.name in named:
        return named[param.name]
    if previous is None:
        return []
    # Named arguments fill their own slots, wherever the caller placed them.
    index = sum(name not in named for name in previous)
    return positional[index] if index < len(positional) else []


def specialized(section: list[Token], parameter: TypeParameter, builtin_bool: bool) -> bool:
    arg = type_argument(section, parameter)
    return len(arg) == 1 and _proof_sort([arg[0].value], builtin_bool)
