"""Set up lexical bindings for a declaration's type, body and record fields."""

from __future__ import annotations

from copy import copy
from dataclasses import replace
from itertools import pairwise

from .collection_callbacks import COLLECTION_METHODS
from .declaration_header import signature_tokens
from .domain_names import DOMAIN_LIMIT, supported_signature
from .identifiers import canonical
from .input_roles import binder_fields, input_domain
from .model import Token
from .names import Declaration, Exports, Record
from .nested import Nested
from .signature_functions import typed_callback
from .signature_proofs import OperandReader
from .specialization import arity
from .type_terms import ARROWS, typed_binders


def _body_binders(n: Nested) -> Exports:
    """Keep the declared arity of a parameter with an explicit result type."""
    values = dict(n.binders)
    for name, domain in typed_binders(n.tokens[n.parameters_start : n.parameters_end]):
        key = canonical(name)
        decl = values.get(key)
        if (
            decl
            and decl.receiver_type
            and not decl.arity
            and any(t.value in ARROWS for t in domain)
        ):
            values[key] = replace(decl, arity=arity([], domain))
    return values


def expression_bindings(n: Nested) -> None:
    """Read receivers and callback operands in their lexical scope.

    A pattern or lambda can replace an outer receiver with a different
    type. Retain that type for link resolution, but restrict evidence about
    proof spans and data goals to recognized method and collection arguments.
    """
    if n.semantic.version or not 0 < len(n.tokens) - n.body <= DOMAIN_LIMIT:
        return
    term = n.tokens[n.body :]
    names = n.props.names.leaves
    if not any(
        t.kind == "ident"
        and (
            t.value.rpartition(".")[2] in COLLECTION_METHODS
            or ("." in t.value and t.value.rpartition(".")[2] in names)
            or (i > 0 and term[i - 1].value == "." and t.value in names)
        )
        for i, t in enumerate(term)
    ):
        return
    local = copy(n)
    local.props = n.implementation
    OperandReader(local, _body_binders(n), focus=set()).read(term, False)


def signature_proofs(n: Nested, result: list[Token]) -> None:
    """Resolve each binder in the scope before its own name is introduced."""
    head = n.tokens[n.parameters_start : n.parameters_end]
    _signature(n, head, result, {})


def constructor_arguments(n: Nested, record: Record) -> None:
    """Each data constructor has its own sequence of dependent inputs.

    A field's type can call a previous argument of this constructor, or a
    parameter of the type. Names cannot escape into the next constructor.
    """
    params = _type_parameters(n)
    for label, end in pairwise([*record.constructors, len(n.tokens)]):
        fields = n.tokens[label + 1 : end]
        if not fields or fields[0].value not in {"(", "{", "⦃", "[", ":"}:
            continue
        split = None
        for i, word in signature_tokens(fields, 0):
            if word in {"|", "deriving"}:
                fields = fields[:i]
                break
            if word == ":" and split is None:
                split = i
        result = fields[split + 1 :] if split is not None else []
        _signature(n, fields[:split], result, dict(params))


def _type_parameters(n: Nested) -> Exports:
    """Share typed parameters, including callbacks, across all alternatives."""
    header = n.tokens[n.parameters_start : n.parameters_end]
    boundary = next(
        (i for i, w in signature_tokens(header, 0) if w in {":", "where", ":="}), len(header)
    )
    params: Exports = {}
    _signature(n, header[:boundary], [], params)
    return n.binders | params


def _signature(n: Nested, head: list[Token], result: list[Token], local: Exports) -> None:
    if not supported_signature(head, result):
        return
    if n.semantic.version and not any(t.value in {"sorry", "admit"} for t in head + result):
        return
    for fields, _ in binder_fields(head):
        if not fields:
            break
        domain, _ = input_domain(n.props, fields[0][1], local)
        if domain:
            OperandReader(n, local).domain(domain)
        value = typed_callback(n.props, domain, local) if domain else Declaration(False)
        for label, _ in fields:
            local[canonical(label)] = value
    OperandReader(n, local).domain(result)


def record_arguments(n: Nested, record: Record, name: str) -> None:
    """A function field is in scope only in later fields of the same record."""
    visible = _type_parameters(n)
    if not record.field_types or n.semantic.version:
        return
    callbacks = {key for key, value in visible.items() if value.inputs}
    for start, end in record.field_types.items():
        label = canonical(n.tokens[start].value)
        signature = n.tokens[start + 1 : end]
        if any(canonical(t.value) in callbacks for t in signature if t.kind == "ident"):
            colon = next((i for i, w in signature_tokens(signature, 0) if w == ":"), len(signature))
            inner = n.props.helper_binders(signature[:colon], visible)
            OperandReader(n, inner).domain(signature[colon + 1 :])
        decl = record.projections.get(name + "." + label, Declaration(False))
        visible[label] = decl
        if decl.field_inputs:
            callbacks.add(label)
