"""Follow functions stored in local values before assigning roles to call arguments.

The ordinary call pass supplies the signature at each resolved token. Here
a binding site, rather than its name, identifies a local value. Only inspect
complete, bounded expressions and preserve the remaining argument order.
"""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass, replace

from .application_terms import application, application_groups, placeholder
from .applications import Signature
from .call_groups import Supplied
from .case_terms import alternatives, separate
from .direct_calls import DirectCalls
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, components
from .input_links import as_value
from .input_roles import function_inputs, lambda_binders, local_inputs
from .model import Token
from .names import Exports, Parameters
from .prop_types import PropNames
from .signature_terms import annotated
from .type_arguments import matched_operands, partition_arguments
from .type_terms import group_indices, lambda_arrow, local_binding, matching_pairs, ungroup


def callback_signature(
    typ: list[Token], props: PropNames, local: Exports, prefix: Parameters = ()
) -> Signature | None:
    """Resolve the result type after the written parameters of a local helper."""
    rest, result = function_inputs(props, typ, local)
    fields = prefix + rest
    if not fields:
        return None
    proves = props.proposition(typ, result)
    if proves or any(p.proof is not None for p in fields):
        return Signature(fields, proves)
    return None


@dataclass(frozen=True, slots=True)
class Value:
    signature: Signature | None = None
    fields: tuple[Value, ...] = ()


_UNKNOWN = Value()


def _pair(value: Value, part: str) -> Value:
    if len(value.fields) < 2:
        return _UNKNOWN
    if part in {"1", "fst"}:
        return value.fields[0]
    if part in {"2", "snd"}:
        return value.fields[1] if len(value.fields) == 2 else Value(fields=value.fields[1:])
    return _UNKNOWN


def _remaining(sig: Signature, args: list[list[Token]], explicit: bool) -> Value:
    if not args:
        return Value(Signature(as_value(sig.inputs, explicit), sig.proves))
    named, ordinary = partition_arguments(args)
    group = Supplied(
        [(v[0].start, v[-1].end) for v in ordinary if v],
        {k: (v[0].start, v[-1].end) for k, v in named.items() if v},
    )
    rest = group.residual(sig.inputs, explicit)
    return Value(Signature(rest, sig.proves)) if rest else _UNKNOWN


class ComputedCalls:
    def __init__(self, calls: DirectCalls):
        self.calls = calls
        self.n = calls.n
        self.t = calls.t
        self.local: dict[int, Value] = {}
        self.fuel = 32 * len(self.t) + DOMAIN_LIMIT

    def _index(self, token: Token) -> int:
        return bisect_left(self.t, token.start, key=lambda t: t.start)

    def _local(self, token: Token) -> Value:
        binder = self.n.local_binder(token)
        if binder is None or binder not in self.local:
            return _UNKNOWN
        item = self.local[binder]
        # x.fst may select a stored function. A method x.compute is
        # a different callee and must go through normal receiver lookup.
        labels = components(canonical(token.value))
        next(labels, None)
        for label in labels:
            item = _pair(item, label)
            if item is _UNKNOWN:
                return item
        return item

    def _name(self, token: Token) -> Value:
        i = self._index(token)
        if sig := self.calls.resolved.get(i):
            return Value(sig)
        return self._local(token)

    def _lambda(self, term: list[Token]) -> Value:
        offset = lambda_arrow(term[1:])
        if not offset or not (fields := lambda_binders(term[1 : offset + 1])):
            return _UNKNOWN
        i = self._index(term[0])
        slots, _ = local_inputs(
            self.n.scope_at(i), fields, self.n.visible_types(term[: offset + 1], i)
        )
        body = ungroup(term[offset + 2 :])
        if body and (call := application(body)):
            head = int(call.explicit)
            if (
                head < len(body)
                and body[head].kind == "ident"
                and canonical(body[head].value) == call.name
                and (sig := self._name(body[head]).signature)
            ):
                slots = self._forward(slots, sig, call.args, call.explicit)
        return Value(Signature(slots)) if any(p.proof is not None for p in slots) else _UNKNOWN

    @staticmethod
    def _forward(
        slots: Parameters, sig: Signature, args: list[list[Token]], explicit: bool
    ) -> Parameters:
        # Only a parameter passed intact can inherit the corresponding role.
        # Collect all constraints before acting on a repeated parameter.
        values = list(matched_operands(sig.inputs, args, explicit))
        if len(values) != len(args):
            return slots
        seen: dict[str, set[bool]] = {}
        for p, arg in values:
            if p.proof is not None and len(x := ungroup(arg)) == 1:
                seen.setdefault(canonical(x[0].value), set()).add(p.proof)
        result = list(slots)
        for j in reversed(range(len(result))):
            item = result[j]
            roles = seen.pop(item.name, set())
            if item.proof is None and item.name != "_" and len(roles) == 1:
                result[j] = replace(item, proof=roles.pop())
        rest = _remaining(sig, args, explicit).signature
        return tuple(result) + (rest.inputs if rest else ())

    def _base(self, term: list[Token], depth: int) -> Value:
        first = term[0]
        if first.value in {"fun", "λ"}:
            return self._lambda(term)
        if binding := local_binding(term):
            return self._value(binding[-1], depth + 1)
        if choices := list(alternatives(term)):
            values = [self._value(arm.result, depth + 1).signature for arm in choices]
            return Value(values[0]) if all(v == values[0] for v in values) else _UNKNOWN
        if len(parts := separate(term)) > 1:
            return Value(fields=tuple(self._value(p, depth + 1) for p in parts))
        if len(term) > 2 and term[-2].value == ".":
            return _pair(self._value(term[:-2], depth + 1), term[-1].value)
        return self._call(term, depth)

    def _callee(self, parts: list[list[Token]], depth: int) -> Value:
        head = parts.pop(0)
        value = self._name(head[0]) if len(head) == 1 else self._value(head, depth + 1)
        while len(parts) >= 2 and parts[0][0].value == ".":
            value = _pair(value, parts[1][0].value)
            del parts[:2]
        return value

    def _call(self, term: list[Token], depth: int) -> Value:
        # Preserve complete argument groups on either side of a pipe.
        outer = group_indices(term, matching_pairs(term), 0, len(term))
        parts = application_groups(term, outer)
        if not parts:
            return _UNKNOWN
        explicit = parts[0][0].value == "@"
        if explicit:
            parts = parts[1:]
        if not parts:
            return _UNKNOWN
        head = self._index(parts[0][0])
        if self.calls._standard_id(head):
            return self._identity(parts[1:], explicit, depth)
        value = self._callee(parts, depth)
        if value.signature:
            return _remaining(value.signature, parts, explicit)
        return value if not parts else _UNKNOWN

    def _identity(self, parts: list[list[Token]], explicit: bool, depth: int) -> Value:
        named, positional = partition_arguments(parts)
        if explicit and "α" not in named:
            next(positional, None)
        inner = named.pop("a", None) or next(positional, None)
        if not inner:
            return _UNKNOWN
        value = self._value(inner, depth + 1)
        args = list(positional)
        if not args:
            return _remaining(value.signature, [], explicit) if value.signature else value
        return _remaining(value.signature, args, False) if value.signature else _UNKNOWN

    def _value(self, tokens: list[Token], depth: int = 0) -> Value:
        self.fuel -= len(tokens)
        if self.fuel < 0 or not tokens or len(tokens) > DOMAIN_LIMIT or depth >= 24:
            return _UNKNOWN
        term, typ = annotated(tokens)
        if typ and not placeholder(typ):
            i = self._index(typ[0])
            return Value(callback_signature(typ, self.n.scope_at(i), self.n.visible_types(typ, i)))
        if len(term) == 1:
            value = self._name(term[0])
            # An evaluated function has filled its ordinary defaults.
            # Keep all positions when @ explicitly requested the full function.
            if value.signature and self.calls._word(self._index(term[0]) - 1) != "@":
                return _remaining(value.signature, [], False)
            return value
        return self._base(term, depth) if term else _UNKNOWN

    def _store(self, pattern: list[Token], value: Value, depth: int = 0) -> None:
        if value is _UNKNOWN or not pattern or depth >= 24:
            return
        if len(pattern) == 1 and pattern[0].kind == "ident" and pattern[0].value != "_":
            self.local[self._index(pattern[0])] = value
        elif pattern[0].value == "(" and value.fields:
            parts = separate(ungroup(pattern))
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

    def _head(self, i: int) -> tuple[Value, int]:
        t = self.t
        if t[i].value == "(" and i in self.n.pairs:
            stop = self.n.pairs[i] + 1
            if stop - i > DOMAIN_LIMIT or stop >= len(t) or stop <= i + 3:
                return _UNKNOWN, i
            value = self._value(t[i:stop])
        elif self.local and t[i].kind == "ident":
            value = self._local(t[i])
            stop = i + 1
        else:
            return _UNKNOWN, i
        while value.fields and stop + 1 < len(t) and t[stop].value == ".":
            value = _pair(value, t[stop + 1].value)
            stop += 2
        return value, stop

    def project(self) -> None:
        self._saved()
        base = self.n.body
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
