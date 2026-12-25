"""Small, non-executing contracts for the pinned CSLib syntax extensions."""

from __future__ import annotations

from collections.abc import Callable
from typing import NamedTuple

from .identifiers import canonical
from .model import Token
from .names import Arity, Declaration
from .notation_forms import Form, atomic_argument
from .open_scope import OpenScope
from .precedence import Binding, Operator
from .syntax import Command, Scope, outer_indices
from .type_terms import group_indices, matching_pairs, ungroup

INFERENCE = "Cslib/Foundations/Logic/InferenceSystem/Defs"
OPERATORS = "Cslib/Foundations/Logic/Operators"
REDUCTION = "Cslib/Foundations/Relation/Attr"
TRANSITION = "Cslib/Foundations/Semantics/LTS/Notation"
MODAL = {
    "Modal": ("Cslib/Logics/Modal/Semantics", "Cslib.Logic.Modal."),
    "BTL": ("Cslib/Logics/BTL/Basic", "Cslib.Logic.Modal.BTL."),
    "HML": ("Cslib/Logics/HML/Basic", "Cslib.Logic.Modal.HML."),
}


def _imported(scope: OpenScope, module: str) -> bool:
    mask = scope.imported.public if scope.exporting else scope.imported.internal
    return bool(scope.index.releases.get(module, 0) & mask)


class Attribute(NamedTuple):
    bundle: str
    suffix: tuple[str, ...]


def _parse(tokens: list[Token]) -> Attribute | None:
    """Parse only a complete attribute with an optional single-token suffix."""
    bundle = ""
    if tokens[0].value == "lts":
        if len(tokens) < 2 or tokens[1].kind != "ident":
            return None
        bundle = canonical(tokens[1].value)
        tokens = tokens[1:]
    if len(tokens) == 1:
        return Attribute(bundle, ())
    suffix = tokens[1].value
    if len(tokens) != 2 or not suffix.startswith('literal:"') or not suffix.endswith('"'):
        return None
    suffix = suffix[9:-1].strip()
    if not (1 <= len(suffix) <= 16 and suffix.isalnum()):
        return None
    return Attribute(bundle, (suffix,))


def _attribute(scope: OpenScope, tokens: list[Token]) -> Attribute | None:
    names = {"reduction_sys": REDUCTION, "lts": TRANSITION}
    pairs = matching_pairs(tokens)
    for start in group_indices(tokens, pairs, 0, len(tokens)):
        if tokens[start].value != "[" or start not in pairs:
            continue
        first = start + 1
        for i in [*group_indices(tokens, pairs, first, pairs[start]), pairs[start]]:
            if tokens[i].value not in {",", "]"}:
                continue
            key = tokens[first].value
            if key in names and _imported(scope, names[key]):
                return _parse(tokens[first:i]) if i > first else None
            first = i + 1
    return None


def _relation(scope: OpenScope, cmd: Command, ns: Scope) -> Declaration | None:
    if cmd.kind == "attribute":
        return scope._find(canonical(cmd.tokens[-1].value), None)
    if not cmd.local_name():
        return None
    key = canonical(ns.name(cmd))
    decl = scope.names.internal.get(key)
    if decl and decl.predicate and decl.arity and decl.arity.required:
        return decl
    # A definition may specialize an existing transition via explicit parameters.
    _, body = cmd.signature()
    if body + 1 < len(cmd.tokens) and cmd.tokens[body].value == "@":
        return scope._find(canonical(cmd.tokens[body + 1].value), None)
    return None


def _bundle(scope: OpenScope, name: str, exposed: bool, relation: Declaration) -> None:
    name = (
        name.removeprefix("_root_.")
        if name.startswith("_root_.")
        else canonical(scope.namespace) + name
    )
    if len(name) > 2048 or name in scope.names.internal:
        return
    n = max(0, relation.arity.required - 3) if relation.arity else 0
    decl = Declaration(False, arity=Arity(n, n), receiver_type="_root_.Cslib.LTS")
    scope.names.register(name, decl, {}, exposed)


def _transition(scope: OpenScope, cmd: Command, ns: Scope) -> None:
    tokens = cmd.rest if cmd.kind == "attribute" else cmd.tokens[: cmd.head]
    if not tokens or len(tokens) > 64 or not (attr := _attribute(scope, tokens)):
        return
    relation = _relation(scope, cmd, ns)
    minimum = 3 if attr.bundle else 2
    if (
        not relation
        or not relation.predicate
        or not relation.arity
        or relation.arity.total < minimum
    ):
        return
    _operators(scope, cmd, ns, attr, relation)


def _exported(ns: Scope, cmd: Command) -> bool:
    return (ns.public or "public" in cmd.modifiers) and not cmd.modifiers & {"private", "local"}


def _operators(
    scope: OpenScope, cmd: Command, ns: Scope, attr: Attribute, relation: Declaration
) -> None:
    exposed = _exported(ns, cmd)
    if attr.bundle:
        _bundle(scope, attr.bundle, exposed, relation)
    namespace = canonical(ns.namespace)
    for arrow in ("⭢", "↠"):
        symbol = (arrow, *attr.suffix)
        parts = (None, "[", None, "]", *symbol, None) if attr.bundle else (None, *symbol, None)
        op = Operator(() if attr.bundle else symbol, Binding(38, 39, 39), True)
        form = Form(parts, op, frozenset())
        scope.notation.include(namespace, form)
        if exposed:
            scope.notation.exported.append((namespace, form))


def register(
    scope: OpenScope,
    cmd: Command,
    ns: Scope,
    typ: list[Token],
    body: int,
    test: Callable[[list[Token]], bool],
) -> None:
    """Track relation attributes and explicit replacements for default inference."""
    if not scope.index.releases:
        return
    if cmd.kind != "instance":
        if cmd.head or cmd.kind == "attribute":
            _transition(scope, cmd, ns)
        return
    target = _default_target(scope, typ)
    if not target:
        return
    local = "local" in cmd.modifiers
    if _exported(ns, cmd):
        scope.names.alternatives.add(target)
    if target == "Nat" and not local:
        _numeric(scope, cmd.tokens[body:], test)
        return
    depth = len(ns.stack) if local else 0
    blocked = scope.notation.alternatives
    blocked[target] = min(depth, blocked.get(target, depth))


def _default_target(scope: OpenScope, typ: list[Token]) -> str:
    """A project may choose a different result universe for the same syntax."""
    if not _imported(scope, INFERENCE) or len(typ) < 2:
        return ""
    cls = scope.nominal(canonical(typ[0].value))
    if cls == "_root_.Cslib.Logic.HasInferenceSystem":
        subject = ungroup(typ[1:])
    elif (
        cls == "_root_.Cslib.Logic.InferenceSystem"
        and canonical(typ[1].value).rpartition(".")[2] == "Default"
    ):
        subject = ungroup(typ[2:])
    else:
        return ""
    if not subject:
        return ""
    if subject[0].value in {"Nat", "ℕ", "_root_.Nat"}:
        return "Nat"
    if not _imported(scope, MODAL["Modal"][0]):
        return ""
    name = scope.nominal(canonical(subject[0].value))
    return "Judgement" if name == "_root_.Cslib.Logic.Modal.Judgement" else ""


def _numeric(scope: OpenScope, value: list[Token], test: Callable[[list[Token]], bool]) -> None:
    words = [t.value for t in value]
    direct = words[:4] == ["⟨", "fun", "_", "=>"] and words[-1:] == ["⟩"]
    unique = scope.notation.numeric_derivation is None
    scope.notation.numeric_derivation = unique and direct and test(value[4:-1])


def _competing(scope: OpenScope, target: str) -> bool:
    mask = scope.imported.public if scope.exporting else scope.imported.internal
    return target in scope.notation.alternatives or bool(
        scope.index.alternatives.get(target, 0) & mask
    )


def _derivation(scope: OpenScope, tokens: list[Token]) -> bool:
    """Only the visible, complete bundled satisfaction judgment has result Prop."""
    if len(tokens) < 2 or not _imported(scope, INFERENCE):
        return False
    notation = scope.notation
    if not notation.exclusive("⇓", "Cslib.Logic.InferenceSystem.", 2):
        return False
    item = tokens[1]
    if len(tokens) == 2 and item.kind == "number" and item.value.isdecimal():
        return bool(notation.numeric_derivation) and not _competing(scope, "Nat")
    if item.value not in MODAL or _competing(scope, "Judgement"):
        return False
    module, namespace = MODAL[item.value]
    if not _imported(scope, module) or not notation.exclusive(item.value, namespace):
        return False
    form = notation.scoped[item.value][namespace][0]
    return atomic_argument(form, tokens[1:])


def judgment(
    scope: OpenScope, tokens: list[Token], tail: list[str], test: Callable[[list[Token]], bool]
) -> bool:
    """Polymorphic logical operators need a proposition at every operand."""
    if not scope.index.releases or len(tokens) > 512:
        return False
    if tail[0] == "⇓" and _derivation(scope, tokens):
        return True
    if not _imported(scope, OPERATORS):
        return False
    return _logical(scope, tokens, tail, test)


def _connective(scope: OpenScope, marker: str) -> bool:
    """Both the ordinary Lean connective and CSLib's version can have result Prop."""
    return not scope.notation.defines(marker) or scope.notation.exclusive(marker, "Cslib.Logic.")


def _logical(
    scope: OpenScope, tokens: list[Token], tail: list[str], test: Callable[[list[Token]], bool]
) -> bool:
    for marker in ("↔", "∨", "∧"):
        if marker in tail and _connective(scope, marker):
            i = next((j for j in outer_indices(tokens) if tokens[j].value == marker), 0)
            return bool(i) and test(tokens[:i]) and test(tokens[i + 1 :])
    return tail[0] == "¬" and _connective(scope, "¬") and test(tokens[1:])
