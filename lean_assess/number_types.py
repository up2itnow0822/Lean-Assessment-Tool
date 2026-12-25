"""When can another input still determine the type of a numeric expression?

A literal such as 0 may have many types. Neither passing it to an
identity function nor spelling that input by name fixes the type.
A written Nat, or a helper returning Nat, does. Read each argument in
the caller's environment and each local function where it was defined.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

from .application_terms import actuals, pipeline, placeholder, read_binders, spine
from .identifiers import canonical
from .model import Token
from .names import Declaration, TypeArguments
from .number_operators import OPERATORS, expression_open
from .syntax import LOCAL_BINDINGS
from .type_arguments import matched_operands, partition_arguments, result_operands, signature_of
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
    fixed: set[str]
    body: list[Token]
    captured: dict[str, Value]


class _Inferred:
    """An unannotated formal whose supplied argument later fixes its type."""


Value = bool | TypeArguments | _Closure | _Inferred


def _closure(head: list[Token], body: list[Token], env: dict[str, Value]) -> _Closure:
    names, fixed = read_binders(head)
    return _Closure(names, fixed, body, env)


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
        if typ and not placeholder(typ):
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
        if not fn.names or len(pairs) != len(fn.names):
            return False
        inner = dict(fn.captured)
        for name, arg in pairs:
            if name:
                if name in fn.fixed:
                    inner[name] = False
                else:
                    inner[name] = True if self.open(arg, env) else _Inferred()
        return self.open(fn.body, inner)

    def _forwarded(
        self, fn: TypeArguments, args: list[list[Token]], explicit: bool, env: dict[str, Value]
    ) -> bool:
        for slot, arg in matched_operands(fn.slots, args, explicit):
            if slot.implicit and slot.name == fn.direct_result and not placeholder(arg):
                return False
        result = list(result_operands(fn, args, explicit))
        return bool(result) and all(self.open(arg, env) for arg in result)

    def _standard(self, name: str, env: dict[str, Value]) -> bool:
        if name in env:
            return False
        resolve = self.scope.resolve
        if not resolve:
            return True
        decl = resolve(name)
        return not (decl.arity or decl.inputs or decl.type_arguments)

    def _core(self, name: str, args: list[list[Token]], env: dict[str, Value]) -> bool | None:
        op = name.removeprefix("_root_.")
        if op not in {"Id.run", "OfNat.ofNat"} or not self._standard(name, env):
            return None
        named, given = partition_arguments(args)
        if "α" in named and not placeholder(named["α"]):
            return False
        if op == "OfNat.ofNat":
            return True
        return self._identity_run(list(given), env)

    def _identity_run(self, values: list[list[Token]], env: dict[str, Value]) -> bool:
        body = ungroup([t for value in values for t in value])
        if body and body[0].value == "do":
            body = body[1:]
        return bool(body and body[0].value in {"return", "pure"} and self.open(body[1:], env))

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
            if (
                not explicit
                and (result := self._core(canonical(head[0].value), parts[1:], env)) is not None
            ):
                return result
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

    def _show(self, term: list[Token], outer: list[int], env: dict[str, Value]) -> bool:
        for i in outer:
            if term[i].value in {"by", "from"}:
                return placeholder(term[1:i]) and (
                    term[i].value == "by" or self.open(term[i + 1 :], env)
                )
        return False

    def _operation(self, term: list[Token], env: dict[str, Value]) -> bool:
        # In a lambda the operator tree is elaborated before actual arguments
        # fix the types of the unannotated formal parameters in its body.
        early: dict[str, Value] = {
            name: True if isinstance(v, _Inferred) else v for name, v in env.items()
        }
        return expression_open(term, lambda t: self.open(t, early))

    def _method(self, term: list[Token], outer: list[int], env: dict[str, Value]) -> bool | None:
        for i in outer:
            if term[i].value == "." and i > 0:
                end = i - 1 if term[i - 1].value == "|>" else i
                return self.open(term[:end], env)
        return None

    def _other(self, term: list[Token], outer: list[int], env: dict[str, Value]) -> bool:
        words = [term[i].value for i in outer]
        if term[0].value == "show":
            return self._show(term, outer, env)
        if ":" in words and ":=" not in words[words.index(":") :]:
            index = outer[words.index(":")]
            return placeholder(term[index + 1 :]) and self.open(term[:index], env)
        # A tactic or match may be elaborated after the result type is known.
        if term[0].value in {"by", "match"}:
            return True
        if (method := self._method(term, outer, env)) is not None:
            return method
        if {"|>", "<|", "$"}.intersection(words):
            return self._call(pipeline(term, outer), env)
        if OPERATORS.intersection(words):
            return self._operation(term, env)
        return self._call(spine(term), env)

    def _single(self, head: Token, env: dict[str, Value]) -> bool:
        if head.kind == "number" or head.value == "_":
            return True
        if head.kind != "ident":
            return False
        root, sep, _ = canonical(head.value).partition(".")
        if sep and root in env:
            return env[root] is True
        return self._lookup(head, env) is True

    def open(self, term: list[Token], env: dict[str, Value]) -> bool:
        self.remaining -= 1
        bare = ungroup(term)
        if not bare or self.remaining < 0:
            return False
        head = bare[0]
        if len(bare) == 1:
            return self._single(head, env)
        if head.value in LOCAL_BINDINGS:
            return self._binding(bare, env)
        outer = group_indices(bare, matching_pairs(bare), 0, len(bare))
        if head.value == "if":
            if not (arms := conditional_arms(bare, outer)):
                return False
            first, last = arms
            return self.open(bare[first + 1 : last], env) and self.open(bare[last + 1 :], env)
        return self._other(bare, outer, env)
