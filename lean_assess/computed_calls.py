"""Follow functions stored in local values before assigning roles to call arguments.

The ordinary call pass supplies the signature at each resolved token. Here
a binding site, rather than its name, identifies a local value. Only inspect
complete, bounded expressions and preserve the remaining argument order.
"""

from __future__ import annotations

from bisect import bisect_left

from .application_terms import Call, application_groups, atoms, placeholder
from .applications import Signature
from .call_groups import Supplied, function_alias
from .call_values import (
    UNKNOWN,
    Value,
    callback_signature,
    choice,
    component,
    other_method,
    projections,
    remaining,
    select,
)
from .case_terms import alternatives, separate
from .collection_callbacks import accepts_element, element_parameter
from .direct_calls import DirectCalls
from .domain_names import DOMAIN_LIMIT
from .forwarded_inputs import Forwarded, section
from .identifiers import canonical, components, first_component
from .input_roles import lambda_binders, local_inputs
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters
from .recursor_inputs import recursor_signature, recursor_slots
from .signature_containers import (
    Receiver,
    indirect_head,
    indirect_inputs,
    lookup_slots,
    named_projection,
    receiver_for,
    selected_inputs,
)
from .signature_functions import saved_call
from .signature_terms import annotated
from .type_arguments import partition_arguments
from .type_terms import group_indices, lambda_arrow, local_binding, matching_pairs


class ComputedCalls:
    def __init__(self, calls: DirectCalls):
        self.calls = calls
        self.n = calls.n
        self.t = calls.t
        self.local = {
            i: Value(Signature(item.inputs, item.witness))
            for i, item in self.n.local_types.elements.items()
            if item.inputs
        }
        self.fuel = 32 * len(self.t) + DOMAIN_LIMIT

    def _index(self, token: Token) -> int:
        return bisect_left(self.t, token.start, key=lambda t: t.start)

    def _local(self, token: Token) -> Value:
        binder = self.n.local_binder(token)
        if binder is None or binder not in self.local:
            return UNKNOWN
        item = self.local[binder]
        # x.fst may select a stored function. A method x.compute is
        # a different callee and must go through normal receiver lookup.
        labels = components(canonical(token.value))
        next(labels, None)
        for label in labels:
            item = component(item, label)
            if item is UNKNOWN:
                return item
        return item

    def _environment(self, term: list[Token], first: int) -> Exports:
        """Expose inferred function inputs to the same expression reader used in types.

        Only a binder outside this term is visible at its start. Nested lets
        and lambdas establish their own bindings while reading the expression.
        """
        env = self.n.visible_types(term, first)
        if not self.local:
            return env
        extra: Exports = {}
        for token in term:
            index = self.n.local_binder(token)
            if index is None or index >= first or index not in self.local:
                continue
            sig = self.local[index].signature
            if not sig or not sig.inputs:
                continue
            key = first_component(canonical(token.value))
            if key not in extra:
                extra[key] = function_alias(env.get(key, Declaration(False)), sig.inputs)
        return env | extra if extra else env

    def _name(self, token: Token) -> Value:
        i = self._index(token)
        if sig := self.calls.resolved.get(i):
            return Value(sig)
        return self._local(token)

    def _lambda(self, term: list[Token], depth: int) -> Value:
        offset = lambda_arrow(term[1:])
        if not offset or not (fields := lambda_binders(term[1 : offset + 1])):
            return UNKNOWN
        i = self._index(term[0])
        slots, _ = local_inputs(
            self.n.scope_at(i), fields, self.n.visible_types(term[: offset + 1], i)
        )

        def bound(t: Token) -> bool:
            binder = self.n.local_binder(t)
            return binder is not None and i < binder <= i + offset

        def identity(t: Token) -> bool:
            return self.calls._standard_id(self._index(t))

        values = Forwarded(bound, identity, self._callee)
        slots = values.infer(slots, term[offset + 2 :], depth + 1)
        return Value(Signature(slots)) if any(p.proof is not None for p in slots) else UNKNOWN

    def _base(self, term: list[Token], depth: int) -> Value:
        first = term[0]
        if first.value in {"fun", "λ"}:
            return self._lambda(term, depth)
        if binding := local_binding(term):
            return self._value(binding[-1], depth + 1)
        if choices := list(alternatives(term)):
            return choice([self._value(arm.result, depth + 1) for arm in choices])
        if first.value == "⟨" and matching_pairs(term).get(0) == len(term) - 1:
            term = term[1:-1]
        if len(parts := separate(term)) > 1:
            return Value(fields=tuple(self._value(p, depth + 1) for p in parts))
        if len(term) > 2 and term[-2].value == ".":
            return component(self._value(term[:-2], depth + 1), term[-1].value)
        return self._call(term, depth)

    def _callee(self, parts: list[list[Token]], depth: int) -> Value:
        head = parts.pop(0)
        fields = projections(head, parts)
        if fields is None:
            return UNKNOWN
        value = self._name(head[0]) if len(head) == 1 else self._value(head, depth + 1)
        return select(value, fields)

    def _call(self, term: list[Token], depth: int) -> Value:
        # Preserve complete argument groups on either side of a pipe.
        outer = group_indices(term, matching_pairs(term), 0, len(term))
        parts = application_groups(term, outer)
        if not parts:
            return UNKNOWN
        explicit = parts[0][0].value == "@"
        if explicit:
            parts = parts[1:]
        if not parts:
            return UNKNOWN
        head = self._index(parts[0][0])
        if self.calls._standard_id(head):
            return self._identity(parts[1:], explicit, depth)
        if field := self._projection(head):
            args = parts[3:] if explicit else parts[1:]
            if not args:
                return UNKNOWN
            item = component(self._value(args[0], depth + 1), field)
            return remaining(item.signature, args[1:], False) if item.signature else UNKNOWN
        value = self._callee(parts, depth)
        if value.signature:
            return remaining(value.signature, parts, explicit)
        return value if not parts else UNKNOWN

    def _projection(self, i: int) -> str:
        token = self.t[i]
        name = canonical(token.value)
        if name.removeprefix("_root_.") not in {"Prod.fst", "Prod.snd"}:
            return ""
        if self.n.local_binder(token) is not None or self.n.scope_at(i)._find(name, None):
            return ""
        return name.rpartition(".")[2]

    def _identity(self, parts: list[list[Token]], explicit: bool, depth: int) -> Value:
        named, positional = partition_arguments(parts)
        if explicit and "α" not in named:
            next(positional, None)
        inner = named.pop("a", None) or next(positional, None)
        if not inner:
            return UNKNOWN
        value = self._value(inner, depth + 1)
        args = list(positional)
        if not args:
            return remaining(value.signature, [], explicit) if value.signature else value
        return remaining(value.signature, args, False) if value.signature else UNKNOWN

    def _value(self, tokens: list[Token], depth: int = 0) -> Value:
        self.fuel -= len(tokens)
        if self.fuel < 0 or not tokens or len(tokens) > DOMAIN_LIMIT or depth >= 24:
            return UNKNOWN
        term, typ = annotated(tokens)
        if typ and not placeholder(typ):
            i = self._index(typ[0])
            return Value(callback_signature(typ, self.n.scope_at(i), self.n.visible_types(typ, i)))
        if len(term) == 1:
            return self._evaluated(term[0])
        if tokens[0].value == "(" and (sig := section(term, self._callee, depth)):
            return Value(sig)
        return self._computed(term, tokens, depth) if term else UNKNOWN

    def _computed(self, term: list[Token], tokens: list[Token], depth: int) -> Value:
        value = self._base(term, depth)
        if value.signature or value.fields:
            return value
        # A matched function or one returned by a lookup has the same
        # signature in the body of a program as it does in a type.
        i = self._index(term[0])
        return saved_call(self.n.scope_at(i), self._environment(term, i), tokens, depth)

    def _evaluated(self, token: Token) -> Value:
        value = self._name(token)
        if value is UNKNOWN and named_projection(token):
            i = self._index(token)
            return saved_call(self.n.scope_at(i), self._environment([token], i), [token])
        # An evaluated function has filled its ordinary defaults.
        # Keep all positions when @ explicitly requested the full function.
        if value.signature and self.calls._word(self._index(token) - 1) != "@":
            return remaining(value.signature, [], False)
        return value

    def _store(self, pattern: list[Token], value: Value, depth: int = 0) -> None:
        if value is UNKNOWN or not pattern or depth >= 24:
            return
        if len(pattern) == 1 and pattern[0].kind == "ident" and pattern[0].value != "_":
            self.local[self._index(pattern[0])] = value
        elif pattern[0].value in {"(", "⟨"} and value.fields:
            parts = separate(pattern[1:-1])
            if len(parts) == len(value.fields):
                for child, item in zip(parts, value.fields, strict=True):
                    self._store(child, item, depth + 1)

    def _saved(self) -> None:
        for start, end in sorted(self.calls.initializers.items(), key=lambda pair: pair[1]):
            after = self.n.pairs.get(start + 1, start + 1) + 1
            if (
                self.calls._word(after) != ":="
                or end - after > DOMAIN_LIMIT
                or after - start > DOMAIN_LIMIT
            ):
                continue
            value = self._value(self.t[after + 1 : end])
            self._store(self.t[start + 1 : after], value)

    def _recursor(self, i: int) -> Value:
        scope = self.n.scope_at(i)
        name = canonical(self.t[i].value)
        local = self.n.visible_types([self.t[i]], i)
        slots = recursor_slots(scope, local, name)
        if not slots:
            return UNKNOWN
        _, end = self.calls._collect(
            i + 1, len(self.t), self.t[i].line, self.calls._indent(i), len(slots)
        )
        if end - i > DOMAIN_LIMIT:
            return UNKNOWN
        call = Call(name, atoms(self.t[i + 1 : end]), self.calls._word(i - 1) == "@")
        return Value(recursor_signature(scope, self.n.visible_types(self.t[i:end], i), call))

    def _indirect(self, i: int) -> tuple[Value, int] | None:
        t = self.t
        if bounds := indirect_head(t, i, self.n.pairs):
            end, stop = bounds
            if stop - i <= DOMAIN_LIMIT:
                receiver = t[i:end]
                env = self._environment(receiver, i)
                field = t[stop - 1].value if stop > end else ""
                if inputs := indirect_inputs(self.n.scope_at(i), env, receiver, field):
                    return Value(Signature(inputs)), stop
        if self.calls._standard_id(i):
            stop = self.calls._limit(i + 1, len(t))
            if stop < len(t) and (
                2 < stop - i <= DOMAIN_LIMIT or stop == i + 2 and named_projection(t[i + 1])
            ):
                return self._value(t[i + 1 : stop]), stop
        return None

    def _group(self, i: int, stop: int) -> tuple[Value, int]:
        """Do not recursively evaluate an ordinary method receiver as a pair.

        A separated `.name` can itself be a constructor argument. Keep
        these calls distinct from adjacent field notation.
        """
        t = self.t
        if not 3 < stop - i <= DOMAIN_LIMIT or stop >= len(t):
            return UNKNOWN, i
        if (
            stop + 1 < len(t)
            and t[stop - 1].end == t[stop].start
            and other_method(t[stop], t[stop + 1])
        ):
            return UNKNOWN, i
        return self._value(t[i:stop]), stop

    def _first(self, i: int) -> tuple[Value, int]:
        if result := self._indirect(i):
            return result
        t = self.t
        if t[i].value.endswith((".rec", ".recOn", ".casesOn")):
            return self._recursor(i), i + 1
        if t[i].value == "(" and i in self.n.pairs:
            return self._group(i, self.n.pairs[i] + 1)
        if field := self._projection(i):
            return self._projected(i, field)
        if t[i].value == "·" and i in self.local and self.calls._word(i + 1) != ".":
            return self.local[i], i + 1
        if self.local and t[i].kind == "ident":
            return self._local(t[i]), i + 1
        return UNKNOWN, i

    def _projected(self, i: int, field: str) -> tuple[Value, int]:
        explicit = self.calls._word(i - 1) == "@"
        start = i + 1
        if explicit:
            for _ in range(2):
                start = self.calls._limit(start, len(self.t))
        stop = self.calls._limit(start, len(self.t))
        if stop <= start or stop >= len(self.t) or stop - i > DOMAIN_LIMIT:
            return UNKNOWN, i
        value = component(self._value(self.t[start:stop]), field)
        if value is UNKNOWN:
            value = self._value(self.t[i - int(explicit) : stop])
        return value, stop

    def _head(self, i: int) -> tuple[Value, int]:
        value, stop = self._first(i)
        t = self.t
        while value.fields and stop + 1 < len(t) and t[stop].value == ".":
            value = component(value, t[stop + 1].value)
            stop += 2
        return value, stop

    def _arguments(
        self, i: int, base: int, start: int, slots: Parameters
    ) -> tuple[list[tuple[Parameter, list[Token]]], int]:
        """Bind the lookup before assigning any labels on the returned function."""
        explicit = i > base and self.calls._word(i - 1) == "@"
        indent = self.calls._indent(i)
        args, end = self.calls._collect(start, len(self.t), self.t[i].line, indent, len(slots))
        # A trailing lambda occupies one position up to its enclosing
        # delimiter, including when the callback is written without parens.
        first = end + int(self.calls._word(end) in {"<|", "$"})
        if accepts_element(slots) and self.calls._word(first) in {"fun", "λ"}:
            stop = self.calls._operand(first, len(self.t), indent)
            if first < stop <= first + DOMAIN_LIMIT:
                args.ordinary.append((first, stop))
                end = stop
        if any(p.receiver for p in slots):
            self.calls._piped(base, i, end, args)
        fields = {p.name for p in slots}
        lookup = Supplied(args.ordinary, {k: v for k, v in args.named.items() if k in fields})
        supplied, _ = lookup._positions(slots, explicit)
        return [(slot, self.t[a:b]) for slot, (a, b) in supplied], end

    def _collections(self, base: int, *, bind: bool) -> None:
        """Bind function-valued elements before evaluating lets inside the callback.

        A lookup may itself use a saved function as its fallback, so resolve
        those calls only after saved values have their signatures.
        """
        elements: dict[int, Declaration] = {}
        eligible = accepts_element if bind else lookup_slots
        for i, sig in self.calls.resolved.items():
            if not eligible(sig.inputs) or not self.calls._head(base, i):
                continue
            start = self.calls._head_end(i)
            matched, end = self._arguments(i, base, start, sig.inputs)
            stop = start - 2 if start > i + 2 else start
            if self.calls._word(stop - 1) == "|>":
                stop -= 1
            scope = self.n.scope_at(i)
            if retained := self.calls.collections.get(i):
                env = self._environment(self.t[start:end], i)
                source = Receiver([], retained)
            else:
                env = self._environment(self.t[i:end], i)
                source = receiver_for(
                    scope, env, self.calls._spelling(i), sig.inputs, self.t[i:stop]
                )
            if bind:
                if item := element_parameter(scope, env, matched, source):
                    self._bind_element(elements, *item)
                continue
            target = selected_inputs(scope, env, sig.inputs, matched, source, self._callback)
            if target:
                self.calls._direct(base, i, len(self.t), sig.inputs + target)

        if elements:
            self.n.local_types.collection_elements(elements)
            self.calls.element_methods(base)

    def _bind_element(
        self, elements: dict[int, Declaration], site: Token, element: Declaration
    ) -> None:
        k = self._index(site)
        if element.receiver_type:
            elements[k] = element
        if element.inputs:
            self.local[k] = Value(Signature(element.inputs))

    def _callback(self, term: list[Token]) -> Parameters:
        sig = self._value(term).signature
        return sig.inputs if sig else ()

    def project(self) -> None:
        base = self.n.body
        self._collections(base, bind=True)
        self._saved()
        self._collections(base, bind=False)
        for i in range(base, len(self.t)):
            if self.fuel < 0 or self.calls.remaining <= 0:
                break
            if i in self.calls.grouped or not self.calls._head(base, i):
                continue
            value, stop = self._head(i)
            sig = value.signature
            if not sig or not sig.inputs or sig.proves:
                continue
            known = self.calls.resolved.get(i)
            if known and len(known.inputs) >= len(sig.inputs):
                continue
            self.calls.grouped[i] = "", stop
            self.calls._direct(base, i, len(self.t), sig.inputs)
