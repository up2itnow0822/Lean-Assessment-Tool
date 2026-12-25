"""Recognize a proof-valued helper inside a parameter type, before scoring links.

For keep {α : Sort u} (a : α) : α, keep paid in an equality is itself
a proof when paid is evidence. With an amount it is part of the program.
A function into Prop constructs a proposition. Its call stays visible.
"""

from __future__ import annotations

from collections.abc import Iterator

from .identifiers import canonical
from .input_roles import binder_fields, input_domain
from .model import Token
from .names import Declaration, Exports
from .nested import Nested
from .prop_types import PropNames
from .type_arguments import matched_operands, result_operands, signature_of
from .type_terms import group_indices, matching_pairs, ungroup

_COMPARE = {"=", "≠", "≍"}
_EXPLICIT = {"Eq", "Ne", "HEq"}


def _parts(term: list[Token]) -> list[list[Token]]:
    """Keep a labelled or parenthesized term in one argument position."""
    pairs = matching_pairs(term)
    return [term[i : pairs.get(i, i) + 1] for i in group_indices(term, pairs, 0, len(term))]


def _operands(domain: list[Token]) -> Iterator[list[Token]]:
    term = ungroup(domain)
    groups = group_indices(term, matching_pairs(term), 0, len(term))
    for i in groups:
        if term[i].value in _COMPARE:
            yield ungroup(term[:i])
            yield ungroup(term[i + 1 :])
            return
    if not term:
        return
    app = _parts(term)
    first = int(term[0].value == "@")
    if len(app) > first + 2 and app[first][0].value.removeprefix("_root_.") in _EXPLICIT:
        for arg in app[first + 1 :]:
            yield ungroup(arg)


def _carries_proof(term: list[Token], props: PropNames, local: Exports, depth: int = 0) -> bool:
    if len(term) < 2 or depth > 12:
        return False
    first = int(term[0].value == "@")
    if term[first].kind != "ident":
        return False
    name = canonical(term[first].value)
    if name in local:
        return False
    signature = signature_of(name, props._head(name, local))
    if signature is None or not signature.direct_result:
        return False
    for operand in result_operands(signature, _parts(term[first + 1 :]), bool(first)):
        arg = ungroup(operand)
        if len(arg) == 1 and props.proof_alias(arg, local):
            return True
        if _carries_proof(arg, props, local, depth + 1):
            return True
    return False


def _hole(arg: list[Token], n: Nested) -> None:
    """Locate a direct placeholder with a known data goal in a signature."""
    arg = ungroup(arg)
    if not arg or arg[-1].value not in {"sorry", "admit"}:
        return
    words = [t.value for t in arg[:-1]]
    if words not in ([], ["by", "exact"], ["by"]):
        return
    if words:
        index = next(i for i, t in enumerate(n.tokens) if t.start == arg[0].start)
        n.data.add(index)
    n.program.signature_holes.add(arg[-1].start)


def _arguments(term: list[Token], n: Nested, local: Exports) -> None:
    """Only a declared input role can establish a data goal without Lean."""
    if len(term) < 2 or not any(t.value in {"sorry", "admit"} for t in term):
        return
    first = int(term[0].value == "@")
    if term[first].kind != "ident":
        return
    inputs = n.props._head(canonical(term[first].value), local).inputs
    if not inputs:
        return
    for slot, arg in matched_operands(inputs, _parts(term[first + 1 :]), bool(first)):
        if slot.proof is False:
            _hole(arg, n)


def _evidence(domain: list[Token], n: Nested, local: Exports) -> None:
    for operand in _operands(domain):
        if _carries_proof(operand, n.props, local):
            if not n.semantic.version:
                n.spans.append((operand[0].start, operand[-1].end))
        else:
            _arguments(operand, n, local)


def signature_proofs(n: Nested, result: list[Token]) -> None:
    """Resolve each binder in the scope before its own name is introduced."""
    head = n.tokens[n.parameters_start : n.parameters_end]
    if len(head) + len(result) > 192:
        return
    if not any(t.value in _COMPARE | _EXPLICIT for t in head + result):
        return
    if n.semantic.version and not any(t.value in {"sorry", "admit"} for t in head + result):
        return
    local: Exports = {}
    for fields, _ in binder_fields(head):
        if not fields:
            break
        domain, _ = input_domain(n.props, fields[0][1], local)
        if domain:
            _evidence(domain, n, local)
        value = n.props.typed_value(domain, local) if domain else Declaration(False)
        for label, _ in fields:
            local[canonical(label)] = value
    _evidence(result, n, local)
