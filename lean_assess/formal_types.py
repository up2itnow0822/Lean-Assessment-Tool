"""When does a comparison inside a local function determine an input type?

An infix comparison shares one operator tree with its arithmetic operands.
A prefix application elaborates its arguments in order. In `Eq (x+1) (7:Nat)`
the type of 7 arrives too late to choose the inputs of the addition. A bare
`x` would still be unified with that second operand.

Track the time at which the result type becomes available. This is a small
source model of Lean.Elab.Extra for a single free formal, without running Lean.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from enum import IntEnum
from typing import NamedTuple

from .application_terms import applied_lambda, atoms, placeholder, spine, split_at
from .case_terms import arms, pattern_label, separate
from .domain_names import free_references
from .identifiers import canonical, first_component
from .model import Token
from .number_operators import OPERATORS
from .number_types import NumberTypes
from .sequence_literals import PREFIXES, opener
from .type_arguments import matched_operands, result_operands, signature_of
from .type_terms import (
    Binding,
    conditional_arms,
    group_indices,
    local_binding,
    matching_pairs,
    ungroup,
)

COMPARISONS = {"=", "≠", "<", ">", "≤", "≥", "<=", ">=", "==", "!="}
_RELATIONS = {"Eq", "Ne", "BEq.beq", "LT.lt", "LE.le", "GT.gt", "GE.ge"}


class _Time(IntEnum):
    EXPECTED = 0  # An explicit type or a previous argument
    TREE = 1  # A concrete leaf in the same tree, even across parentheses
    LATER = 2  # A later argument, after the operator was elaborated
    CALL = 3  # Still open when applying the function


class Input(NamedTuple):
    saved: bool
    inline: bool


def _both(open_type: bool) -> Input:
    return Input(open_type, open_type)


def _wrap(time: _Time) -> _Time:
    """A wrapper ends the current tree but propagates an expected type."""
    return _Time.LATER if time == _Time.TREE else time


def _outer(term: list[Token]) -> list[int]:
    return group_indices(term, matching_pairs(term), 0, len(term))


def _returns(name: str, body: list[Token]) -> bool:
    simple = ungroup(body)
    return len(simple) == 1 and canonical(simple[0].value) == name


def _selector(term: list[Token]) -> str:
    """A standalone 1 in an argument is not a tuple projection."""
    if binding := local_binding(term):
        term = ungroup(binding[-1])
    for i in reversed(_outer(term)):
        if term[i].value == "." and i + 1 < len(term):
            return canonical(term[i + 1].value).rpartition(".")[-1]
    return canonical(term[0].value).rpartition(".")[-1] if term else ""


def _index(
    receiver: list[Token], expr: list[Token], names: frozenset[str], when: _Time, right: bool
) -> Input | None:
    """An earlier operand can constrain GetElem before its instance is chosen."""
    start = opener(receiver)
    if len(receiver) <= start or receiver[start].value != "[":
        return None
    end = matching_pairs(receiver).get(start)
    if end is None:
        return None
    pos = end + 1 if expr is receiver else 1
    if pos >= len(expr) or expr[pos].value != "[":
        return None
    items = separate(receiver[start + 1 : end])
    inputs = all(len(part) == 1 and canonical(part[0].value) in names for part in items)
    return _both(inputs and not right and when == _Time.CALL)


@dataclass
class _Formal:
    names: frozenset[str]
    numbers: NumberTypes
    remaining: int = 32

    def _used(self, term: list[Token]) -> bool:
        return any(key in self.names for _, key in free_references(term))

    def _alias(self, name: str) -> _Formal:
        names = self.names | {name}
        return _Formal(names, replace(self.numbers, formals=names), self.remaining)

    def _operand(self, values: list[list[Token]], infix: bool, fixed: bool = False) -> Input | None:
        if len(values) != 2:
            return None
        first, second = values
        if self._used(first) == self._used(second):
            return None
        right = self._used(second)
        expr, peer = (second, first) if right else (first, second)
        if fixed:
            when = _Time.EXPECTED
        elif self.numbers.flexible(peer):
            when = _Time.CALL
        elif infix:
            when = _Time.TREE
        else:
            when = _Time.EXPECTED if right else _Time.LATER
        return self._read(expr, when, right)

    def _relation(self, term: list[Token]) -> Input | None:
        args = spine(term)
        explicit = bool(args and args[0][0].value == "@")
        if explicit:
            args = args[1:]
        if not args:
            return None
        name = canonical(args[0][0].value)
        core = name.removeprefix("_root_.")
        if core in {"Nat.lt", "Nat.le", "Nat.beq", "Nat.blt", "Nat.ble"}:
            return self._operand(args[1:], False, True)
        if core not in _RELATIONS:
            return None
        decl = self.numbers.resolve(name) if self.numbers.resolve else None
        if not (sig := signature_of(name, decl)):
            return None
        values = []
        fixed = False
        for slot, arg in matched_operands(sig.slots, args[1:], explicit):
            if not slot.implicit:
                values.append(arg)
            elif slot.name == "α":
                fixed = not placeholder(arg)
        return self._operand(values, False, fixed)

    def comparison(self, body: list[Token]) -> Input | None:
        term = ungroup(body)
        if not term or self.remaining <= 0:
            return None
        self.remaining -= 1
        if local := local_binding(term):
            return self._alias_comparison(local)
        outer = _outer(term)
        if any(term[i].value in {"∧", "∨", "→", "->", "↔", "&&", "||"} for i in outer):
            return None
        tests = [i for i in outer if term[i].value in COMPARISONS]
        if tests:
            return self._operand(list(split_at(term, tests)), True)
        return self._relation(term)

    def _alias_comparison(self, local: Binding) -> Input | None:
        name, params, typ, value, result = local
        if name and not params and (not typ or placeholder(typ)) and self._bare(value):
            use = self._alias(name).comparison(result)
            return _both(use.saved) if use else None
        return None

    def _bare(self, term: list[Token]) -> bool:
        simple = ungroup(term)
        return len(simple) == 1 and canonical(simple[0].value) in self.names

    def _operation(self, term: list[Token], cuts: list[int], when: _Time) -> Input | None:
        groups = list(split_at(term, cuts))
        parts = [
            groups[0],
            *(item for i, item in zip(cuts, groups[1:], strict=True) if term[i].value != "^"),
        ]
        # The exponent uses its own type. A concrete peer can constrain
        # the other operands, including across a nested operator.
        affected = []
        for item in parts:
            if self._used(item):
                affected.append(item)
            elif not self.numbers.flexible(item):
                when = _Time.TREE
        if not affected:
            return _both(True)
        if any(term[i].value in {"<<<", ">>>"} for i in cuts):
            return _both(False)
        return self._combine(affected, _Time.TREE if when <= _Time.TREE else _Time.CALL)

    def _combine(self, terms: list[list[Token]], timing: _Time) -> Input | None:
        result = _both(True)
        for term in terms:
            item = self._read(term, timing)
            if item is None:
                return None
            result = Input(result.saved and item.saved, result.inline and item.inline)
        return result

    def _local_use(
        self, name: str, value: list[Token], body: list[Token], when: _Time, right: bool
    ) -> Input | None:
        if not any(k == name for _, k in free_references(body)):
            return self._read(value, _Time.CALL)
        bare = ungroup(value)
        if bare and bare[0].value in {"[", *PREFIXES}:
            index = _index(bare, body, self.names, when, right)
            return index
        if self._bare(value):
            use = self._alias(name)._read(body, _wrap(when), right)
            return _both(use.saved) if use else None
        if not self.numbers.flexible(value):
            return _both(False)
        if self._arithmetic(value) or self._read(value, _Time.EXPECTED) != _both(False):
            return _both(True)
        return self._alias(name)._read(body, _wrap(when), right)

    def _let(self, term: list[Token], when: _Time, right: bool) -> Input | None:
        if not (binding := local_binding(term)):
            return None
        name, params, typ, value, body = binding
        if params or not name:
            return None
        if typ and not placeholder(typ) and self._used(value):
            return _both(False)
        if self._used(value):
            use = self._local_use(name, value, body, when, right)
            return use or self._projection(term, when)
        env = replace(self.numbers, bindings=self.numbers.bindings.copy())
        state = env.define([], typ, value)
        for i, k in free_references(body):
            if k == name:
                env.bindings[body[i].start] = state
        return replace(self, numbers=env)._read(body, _wrap(when))

    def _arithmetic(self, term: list[Token]) -> bool:
        term = ungroup(term)
        return any(term[i].value in OPERATORS for i in _outer(term))

    def _match(self, term: list[Token], when: _Time) -> Input | None:
        rows = list(arms(term))
        if not rows or len(rows[0].subjects) != 1:
            return None
        if not self._used(rows[0].subjects[0]):
            return Input(when > _Time.TREE, when == _Time.CALL)
        if len(rows) == 1 and len(rows[0].alternatives) == 1:
            pat = rows[0].alternatives[0]
            if len(pat) == 1 and (label := pattern_label(pat[0])):
                return self._alias(canonical(label.value))._read(rows[0].result, _wrap(when))
        return None

    def _branches(self, term: list[Token], when: _Time) -> Input | None:
        if term[0].value == "match":
            return self._match(term, when)
        if not (bounds := conditional_arms(term, _outer(term))):
            return None
        left, right = bounds
        parts = [term[left + 1 : right], term[right + 1 :]]
        for i, t in enumerate(parts):
            if self._used(t):
                return self._read(
                    t, _wrap(when) if self.numbers.flexible(parts[1 - i]) else _Time.EXPECTED
                )
        return None

    def _call(self, term: list[Token], when: _Time) -> Input | None:
        name = canonical(term[0].value)
        decl = self.numbers.resolve(name) if self.numbers.resolve else None
        sig = signature_of(name, decl)
        if not sig or not sig.direct_result:
            return None
        args = list(result_operands(sig, atoms(term[1:]), False))
        for i, arg in enumerate(args):
            if not self._used(arg):
                if not self.numbers.flexible(arg):
                    when = _Time.EXPECTED
                continue
            if any(not self.numbers.flexible(t) and not self._used(t) for t in args[i + 1 :]):
                when = min(when, _Time.LATER)
            return self._read(arg, _wrap(when))
        return None

    def _read(self, tokens: list[Token], when: _Time, right: bool = False) -> Input | None:
        term = ungroup(tokens)
        if self.remaining <= 0 or not term:
            return None
        self.remaining -= 1
        head = term[0].value
        if self._bare(term):
            return _both(when == _Time.CALL)
        if head in {"let", "have"}:
            return self._let(term, when, right)
        if head in {"if", "match"}:
            return self._branches(term, when)
        if head == "show":
            at = next((i for i in _outer(term) if term[i].value == "from"), None)
            if at:
                return self._read(
                    term[at + 1 :], _wrap(when) if placeholder(term[1:at]) else _Time.EXPECTED
                )
        return self._parts(term, when, right)

    def _parts(self, term: list[Token], when: _Time, right: bool) -> Input | None:
        outer = _outer(term)
        if any(term[i].value in COMPARISONS for i in outer):
            return self.comparison(term)
        if colon := next((i for i in outer if term[i].value == ":"), None):
            if not placeholder(term[colon + 1 :]):
                when = _Time.EXPECTED
            elif self._arithmetic(term[:colon]):
                when = _Time.CALL
            return self._read(term[:colon], when)
        if cuts := [i for i in outer if term[i].value in OPERATORS]:
            return self._operation(term, cuts, when)
        return _index(term, term, self.names, when, right) or self._other(term, outer, when)

    def _projection(self, term: list[Token], when: _Time) -> Input | None:
        """Compare the projected types with an open and a fixed input.

        A pair can discard its first input. A collection shares the type
        across all members, including the default passed to getD.
        """
        field = _selector(term)
        pair = field in {"fst", "snd", "1", "2"}
        if not pair and field not in {
            "head!",
            "back!",
            "getLast!",
            "getD",
            "headD",
            "getLastD",
            "down",
        }:
            return None
        if not self.numbers.flexible(term):
            return _both(pair)
        fixed = replace(self.numbers, formals=frozenset())
        if fixed.flexible(term) or any(t.value in OPERATORS for t in term):
            return _both(True)
        return _both(when == _Time.CALL)

    def _other(self, term: list[Token], outer: list[int], when: _Time) -> Input | None:
        head = canonical(term[0].value)
        if first_component(head) in self.names and "." in head:
            return Input(True, False)
        if len(outer) > 1 and term[outer[1]].value == "." and self._bare(term[: outer[1]]):
            return Input(True, False)
        if head in {"Nat.succ", "Nat.pred", "Nat.add", "Nat.sub", "Nat.mul"}:
            return _both(False)
        if applied := applied_lambda(term, lambda _value: False):
            params, body = applied
            if len(params) == 1 and _returns(params[0][0], body):
                return self._read(params[0][2], _wrap(when))
            return None
        return self._call(term, when) or self._projection(term, when)


def comparison_input(body: list[Token], names: set[str], numbers: NumberTypes) -> Input | None:
    if len(names) != 1:
        return None
    return _Formal(frozenset(names), numbers).comparison(body)
