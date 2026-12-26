"""Read the remaining parameter layouts of a grouped or partly applied function."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .application_terms import (
    Call,
    actuals,
    application,
    application_groups,
    atomic_arguments,
    lambda_call,
    operands,
    outer_pipes,
    placeholder,
    read_binders,
    spine,
)
from .case_values import subject
from .constructor_types import input_shape
from .identifiers import canonical
from .input_roles import explicit_inputs
from .lambda_applications import invoke
from .mapped_wrappers import available
from .model import Span, Token
from .names import Declaration, Exports, Parameter, Parameters, Shape
from .operand_types import layouts, match_layout
from .pair_fields import LocalSources
from .prop_types import PropNames
from .sequence_literals import index_at, receiver_end
from .signature_terms import annotated, tactic_result
from .type_arguments import matched_operands, partition_arguments
from .type_terms import group_indices, lambda_arrow, local_binding, matching_pairs, ungroup
from .value_scope import complete_application

CallParts = tuple[list[Token], list[list[Token]]]
Input = tuple[list[Token], Shape]


def _identity(
    scope: PropNames, env: Exports, call: Call
) -> tuple[list[Token], Shape | None] | None:
    """An explicit type on id fixes its input before any later coercion."""
    signature = layouts()["id"]
    args = match_layout(signature, call, None)
    if not args or args.missing:
        return None
    typ = args.result_type(signature)
    value = args.values[-1].term
    if typ and not placeholder(typ):
        layout = input_shape(scope, typ, env)
        return (value, layout) if layout and not args.rest else None
    # Only the returned function receives these operands. Preserve each
    # group and decline an ungrouped pipe operand with its own arguments.
    if not atomic_arguments(args.rest) or any(len(operands(p)) != 1 for p in args.rest):
        return None
    return value + [t for part in args.rest for t in part], None


def identity_operand(
    scope: PropNames, env: Exports, term: list[Token]
) -> tuple[list[Token], Shape | None] | None:
    if (call := application(term)) and scope.operation(call.name, env) == "id":
        return _identity(scope, env, call)
    return None


def bare_value(scope: PropNames, env: Exports, term: list[Token]) -> list[Token]:
    """Peel only identities that leave the input type unconstrained."""
    term = ungroup(term)
    while len(term) > 1 and (inner := identity_operand(scope, env, term)) and not inner[1]:
        term = ungroup(inner[0])
    return term


def is_product_projection(name: str) -> bool:
    return name.removeprefix("_root_.") in {"Prod.fst", "Prod.snd"}


def _direct(term: list[Token]) -> bool:
    return (
        term[0].value != "("
        and not is_product_projection(canonical(term[0].value))
        and not any(t.value == "|>" for t in term)
    )


def callee_position(scope: PropNames, env: Exports, term: list[Token]) -> int:
    """Find a grouped getter or the callee after a forward pipe."""
    if _direct(term) or scope.operator_override("|>"):
        return 0
    parts = spine(term)
    if not parts or parts[0][0].kind != "ident":
        return 0
    name = canonical(parts[0][0].value)
    if len(parts) >= 2 and is_product_projection(name) and available(scope, env, name):
        arg = bare_value(scope, env, parts[1])
        if len(arg) == 1:
            return term.index(arg[0])
    return term.index(parts[0][0])


def supplied_to(key: str, term: list[Token]) -> list[list[Token]]:
    call = application(term)
    return call.args if call and call.name == key and not call.explicit else []


def _piped_field(term: list[Token], pos: int) -> CallParts | None:
    """The prefix through |>.fst is the callee, even after an explicit index proof."""
    if pos + 3 >= len(term) or term[pos + 2].value not in {"fst", "snd", "1", "2"}:
        return None
    args = operands(term[pos + 3 :])
    return (term[: pos + 3], args) if atomic_arguments(args) else None


def _piped(scope: PropNames, term: list[Token], pos: int) -> CallParts | None:
    """A forward pipe supplies one value to the entire right-hand side."""
    if not pos or pos + 1 == len(term) or scope.operator_override(term[pos].value):
        return None
    before, after = term[:pos], term[pos + 1 :]
    if term[pos].value == "|>":
        if after[0].value == ".":
            return _piped_field(term, pos)
        before, after = after, before
    # In x |> (Prod.fst pair) i the grouped projection selects the
    # callable. Both i and x are inputs to that same function.
    if before[0].value == "(":
        outer = group_indices(before, matching_pairs(before), 0, len(before))
        if partial := _ordinary(before, outer):
            return partial[0], [*partial[1], after]
    return before, [after]


def _selected(term: list[Token]) -> list[list[Token]]:
    """Keep the proof in fs[i]'h with the index, before the function's arguments."""
    pairs = matching_pairs(term)
    if term[0].kind != "ident" or not index_at(term, pairs, 1):
        return operands(term)
    end = receiver_end(term, pairs)
    while (
        end + 1 < len(term) and term[end].value == "." and term[end + 1].kind in {"ident", "number"}
    ):
        end += 2
    return [term[:end], *operands(term[end:])]


def _ordinary(term: list[Token], outer: list[int]) -> CallParts | None:
    parts = application_groups(term, outer)
    if len(parts) > 2 and parts[1][0].value in {".", "["}:
        parts = _selected(term)
    if len(parts) < 2 or not atomic_arguments(parts[1:]):
        return None
    return parts[0], parts[1:]


def staged_call(scope: PropNames, term: list[Token]) -> CallParts | None:
    """Separate a selected callable from the arguments to that callable."""
    term = ungroup(term)
    if len(term) < 2 or term[0].value in {"let", "have", "fun", "λ", "by", "if", "match", "do"}:
        return None
    pairs = matching_pairs(term)
    right, left = outer_pipes(term, pairs)
    if right >= 0 or left < len(term):
        return _piped(scope, term, left if left < len(term) else right)
    if term[0].value == "(" and (call := lambda_call(term, scope.notation.argument)):
        if not (extra := call[2]):
            return None
        return term[: term.index(extra[0][0])], extra
    return _ordinary(term, group_indices(term, pairs, 0, len(term)))


def _inputs(fn: Declaration, args: list[list[Token]]) -> Iterator[Input]:
    """A named argument can precede a missing index on a stored getter."""
    if fn.witness or fn.predicate or not fn.inputs:
        return
    pairs = list(matched_operands(fn.inputs, args, False))
    if len(pairs) != len(args):
        return
    named, _ = partition_arguments(args)
    complete = complete_application(fn.inputs, args, False)
    for param, arg in pairs:
        if not complete and param.name not in named:
            continue
        if param.shape and param.proof is False and not param.implicit:
            yield arg, param.shape


def staged_inputs(scope: PropNames, env: Exports, stage: CallParts) -> Iterator[Input]:
    """Determine each input in the function's own scope, before a result coercion."""
    head, args = stage
    if head[0].kind != "ident" and head[0].value != "(":
        return
    fn = subject(scope, env, head)
    values = list(_inputs(fn, args))
    if values or len(args) < 2:
        yield from values
        return
    # In Prod.fst pair (v₀ := value), the label belongs to the
    # selected function, not the projection or its implicit types.
    name = canonical(head[0].value)
    if (
        len(head) == 1
        and is_product_projection(name)
        and available(scope, env, name)
        and not partition_arguments(args[:1])[0]
    ):
        yield from _inputs(subject(scope, env, head + args[0]), args[1:])
        return
    # A generic getter may acquire a concrete final slot only once it
    # sees its receiver. Do not re-order named arguments when staging.
    if not partition_arguments(args)[0]:
        prefix = head + [t for part in args[:-1] for t in part]
        yield from _inputs(subject(scope, env, prefix), args[-1:])


class _Applied(NamedTuple):
    token: Token
    call: Call
    header: list[Token]
    body: list[Token]
    origins: tuple[Span, ...] = ()


class WitnessCall(NamedTuple):
    proofs: list[list[Token]]
    pending: Parameters


Bindings = tuple[tuple[int, Span], ...]
Returned = tuple[list[list[Token]], Bindings]


class ReturnedLocals:
    """Follow the result of a small, completely applied helper in the current scope."""

    def __init__(self, sources: LocalSources):
        self.sources = sources
        self.n = sources.n
        self.index = sources.products.index
        self.closures: dict[Span, set[Span]] = {}
        self.remaining = 16 * len(self.n.tokens) + 192

    def _returned(
        self, start: Token, body: list[Token], inputs: list[tuple[str, list[Token]]]
    ) -> Returned:
        """Remember arguments by formal binder, even across calls made by this body."""
        if not body:
            return [], ()
        first, end = self.index[start.start], self.index[body[0].start]
        actual = dict(inputs)
        bindings = {}
        for token in body:
            if token.kind != "ident" or not (arg := actual.get(canonical(token.value))):
                continue
            binder = self.sources.binder(token)
            if binder is not None and first <= binder < end:
                bindings[binder] = self.sources.products.span(arg)
        return [body], tuple(bindings.items())

    def _apply(self, site: _Applied, proof: bool) -> Returned:
        names, _ = read_binders(site.header)
        bound = list(actuals(names, site.call.args))
        if len(names) != len(site.call.args) or len(names) != len(bound):
            return [], ()
        if proof:
            self._closure(site)
        return self._returned(site.header[0], site.body, bound)

    def _closure(self, site: _Applied) -> None:
        """A function into a proposition is itself a proof, including its saved aliases."""
        body, _ = annotated(site.body)
        if body and site.origins:
            key = self.sources.products.span(body)
            self.closures.setdefault(key, set()).update(site.origins)

    def _call(self, term: list[Token], extra: list[list[Token]]) -> tuple[Token, Call] | None:
        """The head of a forward pipe follows the argument even if names repeat."""
        parts = spine(term)
        explicit = bool(parts and parts[0][0].value == "@")
        if explicit:
            parts = parts[1:]
        if not parts or len(parts[0]) != 1 or parts[0][0].kind != "ident":
            return None
        if not atomic_arguments(parts[1:]):
            return None
        token = parts[0][0]
        scope = self.n.scope_at(self.index[token.start])
        if any(t.value in {"|>", "<|", "$"} and scope.operator_override(t.value) for t in term):
            return None
        return token, Call(canonical(token.value), parts[1:] + extra, explicit)

    def _unwrapped(self, term: list[Token]) -> list[Token]:
        while 0 < len(term) <= 96:
            self.remaining -= len(term)
            if self.remaining < 0:
                break
            term, _ = annotated(term)
            if not term or not (child := self.sources.products.identity(term)):
                return term
            term = child
        return []

    def _lambda(
        self, term: list[Token], args: list[list[Token]], origins: list[Span]
    ) -> _Applied | None:
        if not (cut := lambda_arrow(term[1:])):
            return None
        return _Applied(
            term[0], Call("", args, False), term[1 : cut + 1], term[cut + 2 :], tuple(origins)
        )

    def _resolve(self, term: list[Token]) -> _Applied | None:
        """Resolve each saved name where it was bound, keeping operands at their own sites."""
        args: list[list[Token]] = []
        origins: list[Span] = []
        for _ in range(32):
            if not (term := self._unwrapped(term)):
                break
            if term[0].value in {"fun", "λ"}:
                return self._lambda(term, args, origins)
            if not (parsed := self._call(term, args)):
                break
            token, call = parsed
            binder = self.sources.binder(token)
            if binder is None:
                return _Applied(token, call, [], [])
            if call.explicit or canonical(self.n.tokens[binder].value) != call.name:
                break
            if entry := self.sources.functions.get(binder):
                header, (a, b) = entry
                return _Applied(token, call, header, self.n.tokens[a:b], (*origins, (a, b)))
            src = self.sources.sources.get(binder) or self.sources.products.typed.get(binder)
            if not src or src[1] > self.index[token.start]:
                break
            origins.append(src)
            term, args = self.n.tokens[slice(*src)], call.args
        return None

    def _premise(self, term: list[Token], depth: int) -> list[Token]:
        if step := tactic_result(term):
            return step[1]
        if binding := local_binding(term):
            return binding[-1]
        if child := self.sources.products.identity(term):
            return child
        if depth and (called := self._resolve(term)):
            result = self._witness(called, depth - 1)
            if result and len(result.proofs) == 1:
                return result.proofs[0]
        return []

    def _forwarded(self, site: _Applied, depth: int) -> Parameters:
        """An untyped argument must itself supply the proof or a known premise."""
        names, fixed = read_binders(site.header)
        if len(names) != 1 or fixed:
            return ()
        term, _ = annotated(site.body)
        for _ in range(12):
            term = ungroup(term)
            if not term:
                break
            if len(term) == 1 and canonical(term[0].value) == names[0]:
                binder = self.sources.binder(term[0])
                if binder is not None and self.n.tokens[binder] in site.header:
                    return (Parameter(names[0], True),)
                break
            term = self._premise(term, depth)
        return ()

    def _slots(self, applied: _Applied, depth: int) -> Parameters:
        token, call, header = applied.token, applied.call, applied.header
        index = self.index[token.start]
        scope = self.n.scope_at(index)
        if header:
            local = self.n.visible_types(header, self.index[header[0].start])
            result = explicit_inputs(scope, header, local)
            return result[0] if result else self._forwarded(applied, depth)
        local = self.n.visible_types([token], index)
        return scope._head(call.name, local).witness_inputs

    def _witness(self, applied: _Applied, depth: int = 12) -> WitnessCall | None:
        slots = self._slots(applied, depth)
        if not slots:
            return None
        call = applied.call
        pairs = list(matched_operands(slots, call.args, call.explicit))
        if len(pairs) != len(call.args):
            return None
        supplied = {id(p) for p, _ in pairs}
        rest = tuple(p for p in slots if id(p) not in supplied)
        return WitnessCall([arg for p, arg in pairs if p.proof], rest)

    def applied(self, term: list[Token]) -> WitnessCall | None:
        """An apply tactic can leave a goal even when the theorem is a saved alias."""
        if not (site := self._resolve(term)) or not (result := self._witness(site)):
            return None
        if site.header:
            self._closure(site)
            result.proofs.append(site.body)
        return result

    def unary(self, term: list[Token]) -> list[Token]:
        """Only a theorem or a forwarding helper can relate two postponed premises."""
        if not (site := self._resolve(term)) or len(site.call.args) != 1:
            return []
        if site.header:
            return site.call.args[0] if self._forwarded(site, 12) else []
        result = self._witness(site)
        if result and not result.pending and len(result.proofs) == 1:
            return result.proofs[0]
        return []

    def uses(self, term: list[Token], proof: bool) -> Returned:
        if not 1 < len(term) <= 96:
            return [], ()
        scope = self.n.scope_at(self.index[term[0].start])
        if grouped := invoke(scope, term):
            params, body, rest = grouped
            if rest:
                return [], ()
            return self._returned(term[0], body, [(k, a) for k, _, a in params])
        if not (site := self._resolve(term)) or not site.call.args:
            return [], ()
        if site.header:
            return self._apply(site, proof)
        return self._known(site, proof), ()

    def _known(self, site: _Applied, proof: bool) -> list[list[Token]]:
        token, call = site.token, site.call
        if call.name in {"id", "_root_.id"} and len(call.args) == 1 and not call.explicit:
            index = self.index[token.start]
            local = self.n.visible_types([token], index)
            if self.n.scope_at(index).operation(call.name, local) == "id":
                return [call.args[0]]
        if proof and (result := self._witness(site)):
            return result.proofs
        return []
