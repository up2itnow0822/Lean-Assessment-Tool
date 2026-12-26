"""Match a record initializer to the type at a direct use of its binder."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, field, replace

from .application_terms import application, placeholder
from .case_terms import arms, destructured
from .case_values import declared, introductions, subject
from .constructor_types import input_shape
from .identifiers import canonical, first_component
from .input_roles import function_inputs, lambda_binders
from .lambda_applications import invoke
from .local_terms import arithmetic_operands, grouped_receiver
from .mapped_wrappers import unwrapped
from .model import Token
from .names import Declaration, Exports, Parameter, Shape
from .operand_types import layouts, match_layout
from .prop_types import PropNames
from .record_calls import (
    Input,
    bare_value,
    callee_position,
    identity_operand,
    supplied_to,
)
from .record_lambdas import RecordLambda, applied_body, caller_inputs, read_lambda, stored_functions
from .record_sequences import (
    Initializer,
    SequenceSelection,
    Stack,
    pattern_scope,
    selected_call,
    selector_head,
    stored_selection,
    through_alias,
)
from .signature_terms import annotated, tactic_result
from .specialization import callback_parts
from .type_terms import Binding, local_binding, ungroup
from .value_scope import literal_receiver

InputReader = Callable[[PropNames, Exports, list[Token], Shape | None], Iterator[Input]]


def named(term: list[Token], key: str) -> bool:
    return bool(
        key
        and key != "_"
        and len(term) == 1
        and term[0].kind == "ident"
        and canonical(term[0].value) == canonical(key)
    )


def unary_input(scope: PropNames, env: Exports, name: str) -> Shape | None:
    """A unary conversion can have different input and output field orders."""
    inputs = env[name].inputs if name in env else scope.call(name, env)
    ordinary = [p for p in inputs if not p.implicit]
    if len(ordinary) == 1 and ordinary[0].proof is False and not ordinary[0].defaulted:
        return ordinary[0].shape
    return None


def identity_input(scope: PropNames, env: Exports, term: list[Token]) -> Shape | None:
    """A specialized id fixes its input even before it is given a value."""
    call = application(term)
    if not call or scope.operation(call.name, env) != "id":
        return None
    signature = layouts()["id"]
    args = match_layout(signature, call, None)
    if args and not args.rest and args.missing == [1]:
        return input_shape(scope, args.result_type(signature), env)
    return None


def record_lambda(
    scope: PropNames,
    env: Exports,
    term: list[Token],
    inputs: InputReader,
    header: list[Token] | None = None,
) -> RecordLambda | None:
    """Resolve all untyped formals in one traversal of the function body."""

    def infer(local: Exports, body: list[Token]) -> dict[str, Shape]:
        reader = BindingSource(scope, None, inputs)
        reader.read(local, (), body, None)
        return reader.inferred

    return read_lambda(scope, env, term, infer, header)


def _lambda(
    scope: PropNames, env: Exports, term: list[Token], inputs: InputReader
) -> Declaration | None:
    if not (parts := callback_parts(term)) or len(params := lambda_binders(parts[0])) != 1:
        return None
    name, typ = params[0]
    if typ and not placeholder(typ):
        shape = input_shape(scope, typ, env)
    else:
        result, shape = binding_source(scope, env, name, parts[1], inputs)
        if not named(result, name):
            return None
        if not shape:
            return Declaration(False, operation="id")
    return Declaration(False, inputs=(Parameter(name, False, shape=shape),)) if shape else None


def stored_value(
    scope: PropNames, env: Exports, rhs: list[Token], inputs: InputReader
) -> Declaration | None:
    """Infer each stored function before introducing the container's local name."""
    return stored_functions(
        scope, env, ungroup(rhs), lambda part: function(scope, env, part, [], inputs)
    )


def function(
    scope: PropNames, env: Exports, rhs: list[Token], typ: list[Token], inputs: InputReader
) -> Declaration:
    if typ and not placeholder(typ):
        value = declared(scope, typ, env)
        slots = function_inputs(scope, typ, env)[0]
        return replace(value, inputs=slots) if slots else value
    term = ungroup(rhs)
    if len(term) == 1 and scope.operation(canonical(term[0].value), env) == "id":
        return Declaration(False, operation="id")
    if shape := identity_input(scope, env, term):
        return Declaration(False, inputs=(Parameter("a", False, shape=shape),))
    if stored := stored_value(scope, env, term, inputs):
        return stored
    if (fn := record_lambda(scope, env, term, inputs)) and fn.pending:
        return fn.pending
    return _lambda(scope, env, term, inputs) or subject(scope, env, rhs)


Resumed = tuple[Exports, Stack, list[Token]]
Origin = tuple[list[Token], Shape | None]
UNKNOWN = Shape((), constructor=None)


def _local(scope: PropNames, term: list[Token]) -> Binding | None:
    if binding := local_binding(term):
        return binding if binding[0] else None
    if (parts := invoke(scope, term)) and not parts[2]:
        params, body, _ = parts
        if len(params) == 1:
            name, typ, arg = params[0]
            return name, [], typ, arg, body
    return None


def _resume(stack: Stack, i: int, bound: Exports, body: list[Token]) -> Resumed:
    """Mask caller names so they never resolve to an earlier initializer."""
    outer = stack[i].env
    masked = tuple(Initializer(k, [], outer, [], []) for k in bound)
    return outer | bound, stack[:i] + masked, body


def _source(scope: PropNames, stack: Stack, i: int) -> tuple[int, list[Token]]:
    item = stack[i]
    source = ungroup(item.rhs)
    if item.header:
        return i, source
    source = bare_value(scope, item.env, source)
    return stored_selection(scope, stack, i, source)


def _alias(
    scope: PropNames, env: Exports, stack: Stack, i: int, term: list[Token], pos: int
) -> Resumed | None:
    """Resume the saved expression in its defining scope, with the caller's inputs."""
    name = stack[i].name
    if stack[i].typ or not stack[i].rhs:
        return None
    i, source = _source(scope, stack, i)
    item = stack[i]
    if selected := selected_call(scope, env, term, source, name):
        source, term, pos = selected
    hidden = {v.name for v in stack[i:]}
    if not (site := caller_inputs(env, hidden, source, term, pos)):
        return None
    bound, term = site
    if item.header or source and source[0].value in {"fun", "λ"}:
        args = supplied_to(name, term)
        if applied := applied_body(scope, item.env, source, args, env | bound, item.header):
            return _resume(stack, i, bound | applied[0], applied[1])
        return None
    resumed = through_alias(term, name, source, pos)
    return _resume(stack, i, bound, resumed) if resumed else None


def _helper(
    scope: PropNames, env: Exports, binding: Binding, inputs: InputReader
) -> tuple[Declaration, Initializer]:
    """Skip proof bodies while retaining the local name that shadows earlier values."""
    name, head, typ, rhs, _ = binding
    if typ and not input_shape(scope, typ, env):
        return declared(scope, typ, env, head), Initializer(name, [], env, typ, head)
    fn = record_lambda(scope, env, rhs, inputs, head)
    value = fn.pending if fn and fn.pending else Declaration(False)
    return value, Initializer(name, rhs, env, [], head)


def _uses(
    scope: PropNames,
    env: Exports,
    term: list[Token],
    inputs: InputReader,
    layout: Shape | None = None,
) -> Iterator[Origin]:
    """Only a complete return branch or an actual data input can bind a layout."""
    if term[0].value in {"fun", "λ"}:
        return
    if term[0].value in {"if", "bif", "match"}:
        for arm in arms(term):
            if not introductions(arm, scope, env):
                yield arm.result, None
        return
    if arm := destructured(term):
        if arm.annotations and (shape := input_shape(scope, arm.annotations[0], env)):
            yield arm.subjects[0], shape
        return
    if tactic := tactic_result(term):
        if not tactic[0]:
            yield tactic[1], None
        return
    if identity := identity_operand(scope, env, term):
        yield identity
        return
    if fn := record_lambda(scope, env, term, inputs):
        yield from fn.supplied()
        return
    yield from inputs(scope, env, term, layout)


@dataclass(slots=True)
class BindingSource:
    """Read only a bounded chain of uses rooted in the same lexical binder."""

    scope: PropNames
    key: str | None
    inputs: InputReader
    budget: int = 24
    inferred: dict[str, Shape] = field(default_factory=dict)
    conflicts: set[str] = field(default_factory=set)

    def _element(
        self, source: Initializer, term: list[Token], layout: Shape | None
    ) -> Origin | None:
        name, rhs, env, typ, _ = source
        if not (literal := literal_receiver(self.scope, rhs)):
            return None
        owner = literal.receiver_type.removeprefix("_root_.")
        items = unwrapped(self.scope, env, ungroup(rhs), owner)
        if len(items) != 1:
            return None
        path = canonical(term[0].value)[len(name) + 1 :]
        field = SequenceSelection(self.scope, env, term).element(owner, 1, path, layout or UNKNOWN)
        if not field:
            return None
        if typ and (written := input_shape(self.scope, typ, env)) and written.sequence:
            field = written.sequence[1]
        if isinstance(field, str):
            return items[0], self.scope.shape(field)
        return items[0], None if field is UNKNOWN else field

    def _follow(
        self, env: Exports, stack: Stack, i: int, term: list[Token], layout: Shape | None, pos: int
    ) -> Origin | None:
        name, rhs, outer, typ, _ = stack[i]
        if not named(term, name):
            if source := _alias(self.scope, env, stack, i, term, pos):
                return self.read(*source, layout)
            if not (item := self._element(stack[i], term, layout)):
                return None
            return self.read(outer, stack[:i], *item)
        if typ and not placeholder(typ):
            layout = input_shape(self.scope, typ, outer)
            if not layout:
                return None
        return self.read(outer, stack[:i], rhs, layout)

    def _saved(
        self, env: Exports, stack: Stack, term: list[Token], layout: Shape | None
    ) -> Origin | None:
        term = selector_head(self.scope, env, term)
        pos = callee_position(self.scope, env, term)
        if term[pos].kind != "ident":
            return None
        key = first_component(canonical(term[pos].value))
        for i in range(len(stack) - 1, -1, -1):
            if key == stack[i].name:
                return self._follow(env, stack, i, term, layout, pos)
        if (
            self.key is None
            and layout
            and named(term, key)
            and key not in self.conflicts
            and self.inferred.setdefault(key, layout) != layout
        ):
            self.conflicts.add(key)
            del self.inferred[key]
        return (term, layout) if key == self.key else None

    def _bound(
        self, env: Exports, stack: Stack, binding: Binding, layout: Shape | None
    ) -> Origin | None:
        name, head, typ, rhs, body = binding
        if head:
            value, saved = _helper(self.scope, env, binding, self.inputs)
            return self.read(env | {name: value}, (*stack, saved), body, layout)
        saved = Initializer(name, rhs, env, typ, head)
        value = function(self.scope, env, rhs, typ, self.inputs)
        if result := self.read(env | {name: value}, (*stack, saved), body, layout):
            return result
        # A call in a local initializer can constrain an earlier collection
        # even when the body only refers to a field of the call's result.
        # The final result's type does not apply to this separate expression.
        expected = input_shape(self.scope, typ, env) if typ else None
        if typ and not expected:
            return None
        used = self.read(env, stack, rhs, expected)
        return used if used and used[1] else None

    def read(
        self, env: Exports, stack: Stack, body: list[Token], layout: Shape | None
    ) -> Origin | None:
        if self.budget <= 0:
            return None
        self.budget -= 1
        term, typ = annotated(body)
        if not term:
            return None
        if typ and not placeholder(typ):
            layout = input_shape(self.scope, typ, env)
            if not layout:
                return None
        if binding := _local(self.scope, term):
            return self._bound(env, stack, binding, layout)
        return self._expression(env, stack, term, layout)

    def _arithmetic(self, env: Exports, stack: Stack, parts: list[list[Token]]) -> Origin | None:
        """Follow only typed arguments. An arithmetic result never types its operands."""
        uses = [v for p in parts if (v := self.read(env, stack, p, None)) and v[1]]
        if uses and all(shape == uses[0][1] for _, shape in uses):
            return uses[0]
        return None

    def _expression(
        self, env: Exports, stack: Stack, term: list[Token], layout: Shape | None
    ) -> Origin | None:
        if parts := arithmetic_operands(self.scope, term):
            return self._arithmetic(env, stack, parts)
        if len(term) > 1:
            for arg, written in _uses(self.scope, env, term, self.inputs, layout):
                if found := self.read(env, stack, arg, written or layout):
                    return found
        if arm := destructured(term):
            bound = introductions(arm, self.scope, env)
            masked = pattern_scope(arm, env, bound)
            return self.read(env | bound, stack + masked, arm.result, layout)
        if receiver := grouped_receiver(self.scope, term):
            found = self.read(env, stack, receiver, None)
            if found and found[1]:
                return found
        return self._saved(env, stack, term, layout)


def binding_source(
    scope: PropNames,
    env: Exports,
    key: str,
    body: list[Token],
    inputs: InputReader,
    receiver: tuple[Declaration, Shape | None] | None = None,
) -> tuple[list[Token], Shape | None]:
    """Stop at the first unknown call. A nearer typed input replaces the outer layout."""
    key = canonical(key)
    value, layout = receiver or (Declaration(False), None)
    local = env | {key: value}
    return BindingSource(scope, key, inputs).read(local, (), body, layout) or ([], None)


def _invocation_binding(
    scope: PropNames, env: Exports, binding: Binding, inputs: InputReader, depth: int
) -> Iterator[Input]:
    key, head, typ, rhs, body = binding
    if not key:
        return
    # A typed hypothesis can shadow the callback. Skip its proof and continue
    # through the rest of the expression with the new binding in scope.
    if not head and not typ:
        value, shape = binding_source(scope, env, key, body, inputs)
        if shape and named(value, key):
            yield rhs, shape
        if any(t.value in {"⟨", "{"} for t in rhs):
            yield from invocation_inputs(scope, env, rhs, inputs, depth + 1)
    if head:
        fn, _ = _helper(scope, env, binding, inputs)
    else:
        fn = function(scope, env, rhs, typ, inputs)
    inner = env | {canonical(key): fn}
    yield from invocation_inputs(scope, inner, body, inputs, depth + 1)


def invocation_inputs(
    scope: PropNames, env: Exports, term: list[Token], inputs: InputReader, depth: int = 0
) -> Iterator[Input]:
    """Inspect a callback body while its formal still denotes the supplied getter."""
    term = annotated(term)[0]
    if depth >= 12 or len(term) < 2:
        return
    if binding := _local(scope, term):
        yield from _invocation_binding(scope, env, binding, inputs, depth)
        return
    if arm := destructured(term):
        inner = env | introductions(arm, scope, env)
        yield from invocation_inputs(scope, inner, arm.result, inputs, depth + 1)
        return
    for arg, written in _uses(scope, env, term, inputs):
        if written:
            yield arg, written
        yield from invocation_inputs(scope, env, arg, inputs, depth + 1)
    if receiver := grouped_receiver(scope, term):
        yield from invocation_inputs(scope, env, receiver, inputs, depth + 1)
