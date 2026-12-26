"""Structural parts of equalities inside Lean parameter and return types."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .application_terms import DATA_OPERATORS, atoms, placeholder, split_at
from .application_terms import Call as Call
from .application_terms import application as application
from .case_terms import Arm, arms, destructured
from .model import Token
from .sequence_literals import opener
from .syntax import QUANTIFIERS
from .tactic_names import WRAPPERS
from .type_arguments import partition_arguments
from .type_ascriptions import ascribed_domain, shown_domain
from .type_terms import (
    ARROWS,
    Binding,
    conditional_arms,
    group_indices,
    local_binding,
    matching_pairs,
    typed_binders,
    ungroup,
)

_ORDER = {"==", "!=", "<", ">", "≤", "≥", "<=", ">=", "∣", "⊆", "⊂", "⊇", "⊃", "∈", "∉"}
COMPARISONS = {"=", "≠", "≍"}
RELATIONS = {"Eq", "Ne", "HEq"}
_LOGIC = {"∧", "∨", "↔", "<->", "→", "->"}


Binders = tuple[list[Token] | Arm, ...]


class Equation(NamedTuple):
    terms: list[list[Token]]
    homogeneous: bool
    domain: list[Token]
    binders: Binders = ()
    call: Call | None = None
    relation: str = ""


def annotated(term: list[Token]) -> tuple[list[Token], list[Token]]:
    """Return the complete expression and its written type, if any."""
    written: list[Token] = []
    while term:
        bare = ungroup(term)
        if typ := ascribed_domain(term):
            term = bare[: -len(typ) - 1]
        elif typ := shown_domain(bare):
            sep = len(typ) + 1
            # "show T by ..." starts a tactic term at by. Only from
            # is a separator that should be discarded.
            term = bare[sep + int(bare[sep].value == "from") :]
        else:
            return bare, written
        if not written or placeholder(written):
            written = typ
    return [], written


class TacticBody(NamedTuple):
    bindings: list[Binding]
    term: list[Token]
    alternative: bool


def _has_branches(steps: list[Token]) -> bool:
    return len(steps) > 2 and steps[0].value in {"first", "solve"} and steps[1].value == "|"


def _alternatives(steps: list[Token], fuel: int, nested: bool) -> Iterator[TacticBody]:
    cuts = [
        i
        for i in group_indices(steps, matching_pairs(steps), 0, len(steps))
        if steps[i].value == "|"
    ]
    for branch in split_at(steps, cuts):
        yield from _steps(branch, fuel, nested or bool(cuts))


def _leading_step(steps: list[Token]) -> list[Token]:
    """Drop only complete focus braces and the no-op in `by skip; exact x`."""
    if steps[0].value == "{" and matching_pairs(steps).get(0) == len(steps) - 1:
        return steps[1:-1]
    if len(steps) > 1 and steps[0].value == "skip" and steps[1].value == ";":
        return steps[2:]
    return steps


def _steps(steps: list[Token], fuel: int, nested: bool = False) -> Iterator[TacticBody]:
    """Inspect only terms, leaving tactic names and branch labels ungraded."""
    bindings: list[Binding] = []
    while fuel > 0 and (steps := ungroup(steps)):
        fuel -= 1
        if (inner := _leading_step(steps)) is not steps:
            steps = inner
            continue
        if binding := local_binding(steps):
            bindings.append(binding)
            steps = binding[-1]
            continue
        head = steps[0].value
        if head in WRAPPERS - {"fail_if_success"} or head == "·":
            steps = steps[1:]
            continue
        if _has_branches(steps):
            for part in _alternatives(steps[2:], fuel, nested):
                yield TacticBody(bindings + part.bindings, part.term, part.alternative)
        elif head in {"exact", "refine", "refine'"}:
            yield TacticBody(bindings, steps[1:], nested)
        elif head in {"sorry", "admit"} and len(steps) == 1:
            yield TacticBody(bindings, steps, nested)
        return


def tactic_bodies(term: list[Token]) -> Iterator[TacticBody]:
    if term and term[0].value == "by":
        yield from _steps(term[1:], 24)


def tactic_result(term: list[Token]) -> tuple[list[Binding], list[Token]] | None:
    """An alternative result does not decide the type of a saved value."""
    body = next(tactic_bodies(term), None)
    if not body or body.alternative:
        return None
    return body.bindings, body.term


def _explicit(app: Call) -> Equation | None:
    name = app.name.removeprefix("_root_.")
    if name not in RELATIONS:
        return None
    named, positional = partition_arguments(app.args)
    domain = named.pop("α", None)
    if domain is None and app.explicit:
        domain = next(positional, [])
    operands = list(positional)
    if name == "HEq" and app.explicit and "β" not in named and len(operands) > 1:
        operands.pop(1)
    named.pop("β", None)
    operands.extend(named.values())
    if len(operands) != 2:
        return None
    return Equation(operands, name != "HEq", domain or [])


def conditions(term: list[Token]) -> Iterator[list[Token]]:
    """Split a compound test before looking for comparisons on either side."""
    if len(term) < 2:
        return
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    cuts = [i for i in outer if term[i].value in {"&&", "||", "∧", "∨", "↔", "<->"}]
    if cuts:
        yield from split_at(term, cuts)
    elif term[0].value in {"!", "¬"}:
        yield term[1:]


def comparison(term: list[Token]) -> Equation | None:
    """Find the operands of a comparison nested inside a program term."""
    if not any(t.value in COMPARISONS or t.value in _ORDER for t in term):
        return None
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    eq = _direct(term, outer)
    return eq if eq and not eq.call else None


def _logical_parts(
    term: list[Token], outer: list[int], bindings: Binders
) -> Iterator[tuple[list[Token], Binders]]:
    """Preserve the scope of a dependent input across the arrows that follow."""
    start = 0
    for pos, i in enumerate(outer):
        if term[i].value not in _LOGIC:
            continue
        left = term[start:i]
        if (
            pos
            and outer[pos - 1] == start
            and term[i].value in ARROWS
            and (field := next(typed_binders(left), None))
        ):
            yield field[1], bindings
            bindings = (*bindings, left)
        else:
            yield left, bindings
        start = i + 1
    if start:
        yield term[start:], bindings


def branches(term: list[Token]) -> list[list[Token]]:
    if not term or term[0].value != "if":
        return []
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    if split := conditional_arms(term, outer):
        first, last = split
        return [term[1:first], term[first + 1 : last], term[last + 1 :]]
    return []


def _direct(term: list[Token], outer: list[int]) -> Equation | None:
    if len(term) <= 1:
        return None
    for i in outer:
        op = term[i].value
        if op in COMPARISONS:
            return Equation([term[:i], term[i + 1 :]], op != "≍", [])
        if op in _ORDER:
            return Equation([term[:i], term[i + 1 :]], False, [], relation=op)
    app = application(term)
    if not app or not app.args:
        return None
    return _explicit(app) or Equation([term], False, [], call=app)


def _quantified(term: list[Token], outer: list[int]) -> int | None:
    if term[0].value in QUANTIFIERS:
        return next((i for i in outer if term[i].value == ","), None)
    return None


def _numeric(cases: list[Arm], index: int) -> bool:
    return any(
        index < len(row) and row[index] and row[index][0].kind == "number"
        for arm in cases
        for row in arm.alternatives
    )


def inspected(term: list[Token], cases: list[Arm]) -> Iterator[tuple[list[Token], bool | None]]:
    """A branch test and every pattern subject run before the new names exist."""
    if not cases:
        return
    first = cases[0]
    if first.subjects:
        # Match rows refer to the same scrutinee. Visit it only once.
        for i, value in enumerate(first.subjects):
            yield value, False if _numeric(cases, i) else None
    elif term and term[0].value in {"if", "bif"}:
        outer = group_indices(term, matching_pairs(term), 0, len(term))
        if split := conditional_arms(term, outer):
            offset = 3 if first.equations else 1
            yield term[offset : split[0]], False


def _conditions(term: list[Token], bindings: Binders) -> Iterator[tuple[list[Token], Binders]]:
    if children := branches(term):
        condition = children[0]
        if len(condition) > 2 and condition[1].value == ":":
            condition = condition[2:]
        yield condition, bindings
    for arm in arms(term):
        yield arm.result, (*bindings, arm)


def _continuation(term: list[Token], bindings: Binders) -> tuple[list[Token], Binders] | None:
    if unpack := destructured(term):
        return unpack.result, (*bindings, unpack)
    if local := local_binding(term):
        return local[-1], (*bindings, term)
    return None


def equations(domain: list[Token]) -> Iterator[Equation]:
    """Descend through logical combinations without splitting grouped terms."""
    pending: list[tuple[list[Token], Binders]] = [(domain, ())]
    while pending:
        value, bindings = pending.pop()
        term = ungroup(value)
        if not term:
            continue
        outer = group_indices(term, matching_pairs(term), 0, len(term))
        if result := _continuation(term, bindings):
            pending.append(result)
        elif comma := _quantified(term, outer):
            pending.append((term[comma + 1 :], (*bindings, term[1:comma])))
        elif term[0].value in {"¬", "Not"}:
            pending.append((term[1:], bindings))
        elif term[0].value in {"if", "match"}:
            pending.extend(_conditions(term, bindings))
        elif children := list(_logical_parts(term, outer, bindings)):
            pending.extend(children)
        elif term[0].value in {"And", "Or", "Iff"}:
            pending.extend((child, bindings) for child in atoms(term[1:]))
        elif eq := _direct(term, outer):
            yield eq._replace(binders=bindings)


def _fields(inner: list[Token]) -> Iterator[list[Token]]:
    outer = group_indices(inner, matching_pairs(inner), 0, len(inner))
    yield from split_at(inner, [i for i in outer if inner[i].value == ","])


def pieces(term: list[Token]) -> Iterator[tuple[list[Token], bool | None]]:
    """Ordinary pairs and lists contain data. Anonymous constructors can mix roles."""
    if len(term) < 2:
        return
    pairs = matching_pairs(term)
    start = opener(term)
    first = term[start].value
    if first in {"[", "⟨"} and pairs.get(start) == len(term) - 1:
        role = False if first == "[" else None
        for item in _fields(term[start + 1 : -1]):
            yield item, role
        return
    cuts = [i for i in group_indices(term, pairs, 0, len(term)) if term[i].value in DATA_OPERATORS]
    if cuts:
        for item in split_at(term, cuts):
            yield item, False
