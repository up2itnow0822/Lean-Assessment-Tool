"""When can another input still determine the type of a numeric expression?

A literal such as 0 may have many types. Neither passing it to an
identity function nor spelling that input by name fixes the type.
A written Nat, or a helper returning Nat, does. Read each argument in
the caller's environment and each local function where it was defined.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

from .application_terms import actuals, atoms, pipeline, spine, split_at
from .identifiers import canonical
from .model import Token
from .names import Declaration, TypeArguments
from .syntax import LOCAL_BINDINGS
from .type_arguments import matched_operands, result_operands, signature_of
from .type_terms import (
    conditional_arms,
    group_indices,
    lambda_arrow,
    let_parts,
    matching_pairs,
    ungroup,
)


@dataclass
class _Closure:
    names: list[str]
    body: list[Token]
    captured: dict[str, Value]


Value = bool | TypeArguments | _Closure


def _closure(head: list[Token], body: list[Token], env: dict[str, Value]) -> _Closure:
    # An explicitly typed input cannot inherit an unconstrained numeral type.
    names = [canonical(p[0].value) if len(p) == 1 else "" for p in atoms(head)]
    return _Closure(names, body, env)


def _placeholder(typ: list[Token]) -> bool:
    return [t.value for t in ungroup(typ)] == ["_"]


@dataclass
class NumberTypes:
    resolve: Callable[[str], Declaration] | None
    bindings: dict[int, Value] = field(default_factory=dict)
    formals: frozenset[str] = frozenset()

    def flexible(self, arg: list[Token]) -> bool:
        return _Reader(self).open(arg, {})

    def define(self, inputs: list[Token], typ: list[Token], value: list[Token]) -> Value:
        return _Reader(self).define(inputs, typ, value, {})


@dataclass
class _Reader:
    scope: NumberTypes
    remaining: int = 256

    def _lookup(self, token: Token, env: dict[str, Value]) -> Value:
        name = canonical(token.value)
        if name in env:
            return env[name]
        if token.start in self.scope.bindings:
            return self.scope.bindings[token.start]
        if name in self.scope.formals:
            return True
        resolve = self.scope.resolve
        return signature_of(name, resolve(name) if resolve else None) or False

    def define(
        self, inputs: list[Token], typ: list[Token], value: list[Token], env: dict[str, Value]
    ) -> Value:
        if typ and not _placeholder(typ):
            return False
        if inputs:
            return _closure(inputs, value, env)
        term = ungroup(value)
        if term and term[0].value in {"fun", "λ"} and (arrow := lambda_arrow(term)):
            return _closure(term[1:arrow], term[arrow + 1 :], env)
        if len(term) == 2 and term[0].value == "@":
            term = term[1:]
        if len(term) == 1 and term[0].kind == "ident" and term[0].value != "_":
            return self._lookup(term[0], env)
        return self.open(term, env)

    def _applied(self, fn: _Closure, args: list[list[Token]], env: dict[str, Value]) -> bool:
        pairs = list(actuals(fn.names, args))
        if len(pairs) != len(fn.names):
            return False
        inner = dict(fn.captured)
        for name, arg in pairs:
            if name:
                inner[name] = self.open(arg, env)
        return self.open(fn.body, inner)

    def _forwarded(
        self, fn: TypeArguments, args: list[list[Token]], explicit: bool, env: dict[str, Value]
    ) -> bool:
        for slot, arg in matched_operands(fn.slots, args, explicit):
            if slot.implicit and slot.name == fn.direct_result and not _placeholder(arg):
                return False
        result = list(result_operands(fn, args, explicit))
        return bool(result) and all(self.open(arg, env) for arg in result)

    def _call(self, parts: list[list[Token]], env: dict[str, Value]) -> bool:
        if not parts:
            return False
        explicit = parts[0][0].value == "@"
        if explicit:
            parts = parts[1:]
        if len(parts) < 2:
            return False
        head = ungroup(parts[0])
        if not head:
            return False
        if head[0].value in {"fun", "λ"}:
            fn = self.define([], [], head, env)
        else:
            fn = self._lookup(head[0], env)
        if isinstance(fn, _Closure):
            return self._applied(fn, parts[1:], env)
        if isinstance(fn, TypeArguments):
            return self._forwarded(fn, parts[1:], explicit, env)
        return False

    def _binding(self, term: list[Token], env: dict[str, Value]) -> bool:
        parsed = let_parts(term)
        if not parsed:
            return False
        name, head, typ, value, body = parsed
        item = self.define(head, typ, value, env)
        return self.open(body, env | {name: item})

    def _other(self, term: list[Token], outer: list[int], env: dict[str, Value]) -> bool:
        words = [term[i].value for i in outer]
        if term[0].value == "show" and "from" in words:
            index = outer[words.index("from")]
            return _placeholder(term[1:index]) and self.open(term[index + 1 :], env)
        if ":" in words:
            index = outer[words.index(":")]
            return _placeholder(term[index + 1 :]) and self.open(term[:index], env)
        if {"|>", "<|", "$"}.intersection(words):
            return self._call(pipeline(term, outer), env)
        cuts = [i for i in outer if term[i].value in {"+", "-", "*", "/", "%", "^"}]
        if cuts:
            return all(self.open(item, env) for item in split_at(term, cuts))
        return self._call(spine(term), env)

    def open(self, term: list[Token], env: dict[str, Value]) -> bool:
        self.remaining -= 1
        bare = ungroup(term)
        if not bare or self.remaining < 0:
            return False
        head = bare[0]
        if len(bare) == 1:
            if head.kind == "number" or head.value == "_":
                return True
            return head.kind == "ident" and self._lookup(head, env) is True
        if head.value in LOCAL_BINDINGS:
            return self._binding(bare, env)
        outer = group_indices(bare, matching_pairs(bare), 0, len(bare))
        if head.value == "if":
            if not (arms := conditional_arms(bare, outer)):
                return False
            first, last = arms
            return self.open(bare[first + 1 : last], env) and self.open(bare[last + 1 :], env)
        return self._other(bare, outer, env)
