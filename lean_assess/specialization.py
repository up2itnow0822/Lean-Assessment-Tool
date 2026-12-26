"""Track simple sort parameters through ordinary, named and explicit applications."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from itertools import chain

from .identifiers import canonical
from .model import Token
from .names import Arity, Declaration, TypeParameter
from .syntax import FUN_ARROWS, LOCAL_BINDINGS
from .type_arguments import partition_arguments
from .type_terms import (
    ARROWS,
    arrow_domains,
    group_indices,
    let_parts,
    matching_pairs,
    proposition_sort,
    result_forms,
    typed_binders,
    ungroup,
)


@dataclass(frozen=True, slots=True)
class Argument:
    name: str
    visible: bool
    sort: bool = False
    optional: bool = False


def _operands(body: list[Token]) -> list[list[Token]]:
    """Two arguments, allowing a unary sign or anonymous constructor."""
    pairs = matching_pairs(body)
    slots = group_indices(body, pairs, 1, len(body))
    if len(slots) == 3 and body[slots[1]].value in {"-", ".", "@"}:
        return [body[1 : slots[1]], body[slots[1] :]]
    if len(slots) != 2:
        return []
    return [body[i : pairs.get(i, i) + 1] for i in slots]


def optional_parts(typ: list[Token]) -> tuple[str, list[Token], list[Token]] | None:
    """Read the carrier and initializer in declaration order, including labels."""
    body = ungroup(typ)
    if body and body[0].value == "@":
        body = body[1:]
    if len(body) < 3:
        return None
    name = canonical(body[0].value)
    kind = name.removeprefix("_root_.")
    if kind not in {"optParam", "autoParam"}:
        return None
    labels = ["α", "default" if kind == "optParam" else "tactic"]
    inputs, positional = partition_arguments(_operands(body))
    for label in labels:
        if label not in inputs:
            value = next(positional, None)
            if not value:
                return None
            inputs[label] = value
    if set(inputs) != set(labels):
        return None
    return name, inputs[labels[0]], inputs[labels[1]]


def optional_type(typ: list[Token]) -> bool:
    """Lean.Elab.App accepts optParam and autoParam at an ordinary call."""
    return optional_parts(typ) is not None


def _group(tokens: list[Token]) -> Iterator[Argument]:
    """One binder can name several parameters with the same type."""
    visible = tokens[0].value == "("
    indices = group_indices(tokens, matching_pairs(tokens), 1, len(tokens) - 1)
    assigned = visible and any(tokens[i].value == ":=" for i in indices)
    named = False
    optional = assigned
    for label, typ in typed_binders(tokens):
        if not named and visible:
            optional = assigned or optional_type(typ)
        named = True
        sort = bool(typ) and typ[0].value in {"Type", "Sort"}
        yield Argument(canonical(label), visible, sort, optional)
    if not named:
        # In "(n := 0)" the type is inferred. The default is still explicit.
        name = canonical(tokens[1].value) if assigned else ""
        yield Argument(name, visible, optional=assigned or optional_type(tokens))


def _parameters(header: list[Token], bare: bool = False) -> Iterator[Argument]:
    pairs = matching_pairs(header)
    for i in group_indices(header, pairs, 0, len(header)):
        if bare and header[i].value in {":", ":=", "where", "extends", "|", "deriving"}:
            break
        if bare and header[i].kind == "ident":
            yield Argument(canonical(header[i].value), True)
            continue
        if i not in pairs or header[i].value not in {"(", "{", "⦃", "["}:
            continue
        if i and header[i - 1].value in {".", "@"}:
            continue
        yield from _group(header[i : pairs[i] + 1])


def _domains(typ: list[Token]) -> Iterator[Argument]:
    """Count unnamed arrow domains too, as in Nat → (T : Type) → T → T."""
    for domain in arrow_domains(typ):
        if domain[0].value in {"∀", "forall"}:
            yield from _parameters(domain[1:], bare=True)
        elif matching_pairs(domain).get(0) == len(domain) - 1:
            yield from _group(domain)
        else:
            yield Argument("", True, optional=optional_type(domain))


def arity(header: list[Token], typ: list[Token]) -> Arity:
    """A default can supply its own parameter, never a required sibling."""
    required = total = 0
    for param in chain(_parameters(header, bare=True), _domains(typ)):
        if param.visible:
            total += 1
            if not param.optional:
                # Only trailing defaults can be omitted in a positional call.
                required = total
    return Arity(required, total)


def callback_parts(term: list[Token]) -> tuple[list[Token], list[Token]] | None:
    """A leading bar can bind a single variable over exactly one clause."""
    if len(term) >= 5 and term[0].value in {"fun", "λ"} and term[1].value == "|":
        if (
            term[2].kind == "ident"
            and term[3].value in FUN_ARROWS
            and all(t.value != "|" for t in term[4:])
        ):
            return term[2:3], term[4:]
        return None
    return lambda_parts(term)


def lambda_parts(rhs: list[Token]) -> tuple[list[Token], list[Token]] | None:
    """Treat a short direct lambda alias like the equivalent declaration header."""
    if len(rhs) > 96 or not rhs or rhs[0].value not in {"fun", "λ", "("}:
        return None
    term = ungroup(rhs)
    if len(term) < 4 or term[0].value not in {"fun", "λ"} or term[1].value == "|":
        return None
    for pos in group_indices(term, matching_pairs(term), 1, len(term) - 1):
        if term[pos].value in FUN_ARROWS:
            return term[1:pos], term[pos + 1 :]
    return None


def _type_parameter(
    header: list[Token], typ: list[Token], name: str, *, relation: bool = False
) -> TypeParameter | None:
    visible = []
    every = []
    for param in chain(_parameters(header), _domains(typ)):
        if param.name == name and (param.sort or relation):
            return TypeParameter(
                name, tuple(visible) if param.visible else None, tuple(every), relation
            )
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


def _target_universe(domain: list[Token]) -> str | None:
    if not domain or domain[0].value not in {"outParam", "semiOutParam"}:
        return None
    inner = ungroup(domain[1:])
    if len(inner) >= 4 and inner[-3].value in ARROWS and inner[-2].value == "Sort":
        return inner[-1].value
    return None


def _imax_universe(typ: list[Token]) -> str | None:
    if len(typ) < 6 or typ[0].value != "Sort":
        return None
    if [t.value for t in typ[1:3]] != ["(", "imax"] or typ[-1].value != ")":
        return None
    if any(t.kind != "ident" for t in typ[3:-1]):
        return None
    return typ[-2].value


def _output_relation(header: list[Token], typ: list[Token]) -> TypeParameter | None:
    """Sort (imax … w) is Prop exactly when the last universe is zero.

    Recognize a named output relation ending in Sort w, as in Init.Prelude.Trans.
    More complex universe expressions require the compiler.
    """
    universe = _imax_universe(typ)
    if universe is None:
        return None
    target = None
    for position, (name, domain) in enumerate(typed_binders(header)):
        if position >= 256:
            return None
        if _target_universe(domain) == universe:
            if target is not None:
                return None
            target = canonical(name)
    if target is None:
        return None
    return _type_parameter(header, [], target, relation=True)


def declared_result(
    typ: list[Token],
    header: list[Token] | None = None,
    protected: bool = False,
    *,
    builtin_bool: bool = True,
) -> Declaration:
    """A Bool value coerces to a proposition only when it is used as a type."""
    if header and (relation := _output_relation(header, typ)):
        return Declaration(False, protected, relation)
    tails = list(_tails(typ))
    if len(tails) == 1 and len(tails[0]) == 1 and (header or len(typ) > 1):
        name = canonical(tails[0][0])
        if parameter := _type_parameter(header or [], typ, name):
            return Declaration(False, protected, parameter)
    return Declaration(all(_proof_sort(t, builtin_bool) for t in tails), protected)


def _arguments(args: list[Token]) -> Iterator[tuple[str, list[Token]]]:
    pairs = matching_pairs(args)
    start = 0
    if len(args) > 2 and args[0].value == "." and args[1].value == "{" and 1 in pairs:
        start = pairs[1] + 1  # explicit universe levels
    for i in group_indices(args, pairs, start, len(args)):
        end = pairs.get(i, i) + 1
        arg = ungroup(args[i:end])
        if len(arg) >= 3 and arg[1].value == ":=":
            yield canonical(arg[0].value), ungroup(arg[2:])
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
