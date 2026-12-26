"""When can another input still determine the type of a numeric expression?

A literal such as 0 may have many types. Neither passing it to an
identity function nor spelling that input by name fixes the type.
A written Nat, or a helper returning Nat, does. Read each argument in
the caller's environment and each local function where it was defined.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, replace

from .application_terms import actuals, atoms, pipeline, placeholder, read_binders, spine
from .identifiers import canonical
from .library import LIBRARY
from .model import Token
from .names import Declaration, TypeArguments
from .number_blocks import pattern_result
from .number_fields import Fields, Methods, State, common, literal
from .number_operators import OPERATORS, expression_open
from .syntax import LOCAL_BINDINGS
from .type_arguments import matched_operands, partition_arguments, result_operands, signature_of
from .type_terms import (
    Binding,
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


Value = State | TypeArguments | _Closure | _Inferred


def _closure(head: list[Token], body: list[Token], env: dict[str, Value]) -> _Closure:
    names, fixed = read_binders(head)
    return _Closure(names, fixed, body, env)


def _statement(body: list[Token]) -> Binding | None:
    current = let_parts(body)
    if not current and len(body) > 4 and body[2].value in {"←", "<-"} and body[3].value == "pure":
        # The action pure v supplies v to the continuation. An
        # annotation on the bound name would fix its type first.
        current = let_parts([*body[:2], replace(body[2], value=":="), *body[4:]])
    return current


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
        return self._initializer(term, env)

    def _initializer(self, term: list[Token], env: dict[str, Value]) -> Value:
        if len(term) == 2 and term[0].value == "@":
            term = term[1:]
        if (
            len(term) == 1
            and term[0].kind == "ident"
            and term[0].value != "_"
            and "." not in term[0].value
        ):
            return self._lookup(term[0], env)
        return self.value(term, env)

    def _applied(self, fn: _Closure, args: list[list[Token]], env: dict[str, Value]) -> State:
        pairs = list(actuals(fn.names, args))
        if not fn.names or len(pairs) != len(fn.names):
            return False
        inner = dict(fn.captured)
        for name, arg in pairs:
            if name:
                if name in fn.fixed:
                    inner[name] = False
                else:
                    value = self.value(arg, env)
                    inner[name] = _Inferred() if value is False else value
        return self.value(fn.body, inner)

    def _map(self, func: list[Token], item: State, env: dict[str, Value]) -> State:
        """A typed callback can close the output even over a list of open literals."""
        fn = self.define([], [], func, env)
        if isinstance(fn, _Closure) and len(fn.names) == 1:
            name = fn.names[0]
            value: Value = False if name in fn.fixed else (_Inferred() if item is False else item)
            return self.value(fn.body, fn.captured | {name: value})
        if isinstance(fn, TypeArguments) and fn.direct_result:
            params = [p for p in fn.slots if not p.implicit]
            if len(params) == 1 and not params[0].nested and params[0].variable == fn.direct_result:
                return item
        return False

    def _methods(self, env: dict[str, Value]) -> Methods:
        return Methods(lambda t: self.value(t, env), lambda f, x: self._map(f, x, env))

    def _forwarded(
        self, fn: TypeArguments, args: list[list[Token]], explicit: bool, env: dict[str, Value]
    ) -> State:
        for slot, arg in matched_operands(fn.slots, args, explicit):
            if slot.implicit and slot.name == fn.direct_result and not placeholder(arg):
                return False
        result = list(result_operands(fn, args, explicit))
        return common(self.value(arg, env) for arg in result) if result else False

    def _standard(self, name: str, env: dict[str, Value]) -> bool:
        if name in env:
            return False
        resolve = self.scope.resolve
        if not resolve:
            return True
        decl = resolve(name)
        # Recording the arguments of a built-in lookup does not shadow it.
        # A project method of the same name still has its own declaration.
        if decl is LIBRARY.declarations.get(name.removeprefix("_root_.")):
            return True
        return not (decl.arity or decl.inputs or decl.type_arguments)

    def _core(
        self, name: str, args: list[list[Token]], env: dict[str, Value], explicit: bool
    ) -> State | None:
        op = name.removeprefix("_root_.")
        if not self._standard(name, env):
            return None
        if op not in {"Id.run", "OfNat.ofNat"}:
            return self._methods(env).prefix(op, args, explicit)
        if explicit:
            return None
        named, given = partition_arguments(args)
        if "α" in named and not placeholder(named["α"]):
            return False
        if op == "OfNat.ofNat":
            return True
        return self._identity_run(list(given), env)

    def _identity_run(self, values: list[list[Token]], env: dict[str, Value]) -> State:
        """Id.run can delay its result even after a chain of ordinary local lets."""
        body = ungroup([t for value in values for t in value])
        if body and body[0].value == "do":
            body = body[1:]
        return self._statements(body, env)

    def _statements(self, body: list[Token], env: dict[str, Value]) -> State:
        while body and body[0].value in LOCAL_BINDINGS:
            if len(body) > 1 and body[1].value in {"(", "⟨"}:
                return pattern_result(body)
            current = _statement(body)
            if not current or not current[0]:
                return False
            name, head, typ, value, body = current
            env = env | {name: self.define(head, typ, value, env)}
        if body and body[0].value in {"return", "pure"}:
            return self.value(body[1:], env)
        return False

    def _call(self, parts: list[list[Token]], env: dict[str, Value]) -> State:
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
                head[0].start not in self.scope.bindings
                and (result := self._core(canonical(head[0].value), parts[1:], env, explicit))
                is not None
            ):
                return result
            fn = self._lookup(head[0], env)
        if isinstance(fn, _Closure):
            return self._applied(fn, parts[1:], env)
        if isinstance(fn, TypeArguments):
            return self._forwarded(fn, parts[1:], explicit, env)
        return False

    def _binding(self, term: list[Token], env: dict[str, Value]) -> State:
        if len(term) > 1 and term[1].value == "⟨":
            return True
        parsed = let_parts(term)
        if not parsed:
            return False
        name, head, typ, value, body = parsed
        if not name and head and head[0].value in {"(", "⟨"}:
            # Destructuring lets elaborate as a match with a deferred result.
            return True
        item = self.define(head, typ, value, env)
        return self.value(body, env | {name: item})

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

    def _method(self, term: list[Token], outer: list[int], env: dict[str, Value]) -> State | None:
        methods = self._methods(env)
        if (choice := methods.dotted(term, outer)) is not None:
            return choice
        root, sep, method = canonical(term[0].value).partition(".")
        if sep and root in env:
            value = env[root]
            if isinstance(value, (Fields, bool)):
                return methods.project(value, method, atoms(term[1:]))
            return False
        return None

    def _other(self, term: list[Token], outer: list[int], env: dict[str, Value]) -> State:
        words = [term[i].value for i in outer]
        if term[0].value == "show":
            return self._show(term, outer, env)
        if term[0].value.removeprefix("_root_.") == "Id.run" and term[1].value == "do":
            return self._call(spine(term), env)
        if ":" in words and ":=" not in words[words.index(":") :]:
            index = outer[words.index(":")]
            return self.value(term[:index], env) if placeholder(term[index + 1 :]) else False
        # A tactic or match may be elaborated after the result type is known.
        if term[0].value in {"by", "match"}:
            return True
        return self._expression(term, outer, env)

    def _expression(self, term: list[Token], outer: list[int], env: dict[str, Value]) -> State:
        words = {term[i].value for i in outer}
        if (group := literal(term, lambda t: self.value(t, env))) is not None:
            return group
        if OPERATORS.intersection(words):
            return self._operation(term, env)
        if (method := self._method(term, outer, env)) is not None:
            return method
        if {"|>", "<|", "$"}.intersection(words):
            return self._call(pipeline(term, outer), env)
        return self._call(spine(term), env)

    def _single(self, head: Token, env: dict[str, Value]) -> State:
        if head.kind == "number" or head.value == "_":
            return True
        if head.kind != "ident":
            return False
        name = canonical(head.value)
        if (
            name in {"none", "Option.none", "_root_.none", "_root_.Option.none"}
            and self._standard(name, env)
            and head.start not in self.scope.bindings
        ):
            return Fields("Option", (True,))
        if "." in head.value and (result := self._method([head], [0], env)) is not None:
            return result
        value = self._lookup(head, env)
        return value if isinstance(value, Fields) else value is True

    def open(self, term: list[Token], env: dict[str, Value]) -> bool:
        return self.value(term, env) is True

    def value(self, term: list[Token], env: dict[str, Value]) -> State:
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
            if bare[1].value == "let":
                # An if-let uses a matcher. Its result can be delayed.
                return True
            first, last = arms
            return common(
                self.value(arm, env) for arm in (bare[first + 1 : last], bare[last + 1 :])
            )
        return self._other(bare, outer, env)
