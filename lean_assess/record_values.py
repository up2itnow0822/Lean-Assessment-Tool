"""Read record labels, updates and nested assignments inside a value."""

from collections.abc import Callable, Iterator

from .application_terms import Call, application
from .collection_context import surrounding
from .collection_operands import LayoutReader
from .constructor_types import input_shape
from .identifiers import canonical, components
from .input_roles import lambda_binders
from .local_scopes import ASSIGNMENTS, LocalScopes
from .mapped_wrappers import standard, unwrapped
from .model import Token
from .names import FieldType, Parameter, Shape
from .record_lambdas import returned_body
from .record_origins import Initializers
from .records import Projection
from .sequence_literals import opener
from .signature_terms import annotated
from .statements import last_action, statements
from .syntax import outer_indices
from .type_terms import group_indices, group_span, lambda_arrow
from .value_scope import literal_type


def _statement(t: list[Token], i: int) -> bool:
    if i == 0 or i + 2 >= len(t) or t[i + 1].value not in ASSIGNMENTS or t[i].kind != "ident":
        return False
    previous = t[i - 1]
    if previous.value == "{":
        return i >= 2 and t[i - 2].value == "do"
    if previous.value in {"let", "have", "mut", "(", "where", "with", ",", "."}:
        return False
    return previous.line < t[i].line or previous.value in {";", "do", "then", "else", "=>", "⇒"}


def _separator(t: list[Token], binder: int) -> int | None:
    """Read a single mutable name, its optional type and the start of its value."""
    head = t[binder + 1 : binder + 97]
    if not head:
        return None
    if head[0].value in ASSIGNMENTS:
        return binder + 1
    if head[0].value == ":":
        for j in outer_indices(head):
            if head[j].value in ASSIGNMENTS:
                return binder + 1 + j
            if head[j].value in {";", "let", "return"}:
                break
    return None


def _payload(n: Projection, separator: int, stop: int) -> tuple[int, int] | None:
    """For `x ← pure v` the record is v. A local pure can change its type."""
    t = n.tokens
    i = separator + 1
    if i >= stop:
        return None
    original = i, stop
    i, stop = group_span(t, n.pairs, i, stop)
    if t[separator].value == ":=":
        if i >= stop or t[i].value not in {"←", "<-"}:
            return original
        i, stop = group_span(t, n.pairs, i + 1, stop)
    if i + 1 < stop and t[i].value == "do":
        # A return can exit the enclosing action. Only the final pure
        # expression of a nested block gives the new value of this local.
        if stop - i > 512 or not (last := last_action(t, n.pairs, i, stop)):
            return None
        i, stop = group_span(t, n.pairs, *last)
    return _pure_operand(n, i, stop)


def _pure_operand(n: Projection, i: int, stop: int) -> tuple[int, int] | None:
    if i + 1 >= stop:
        return None
    t = n.tokens
    scope = n.scope_at(i)
    head = t[i]
    if not standard(scope, n.visible_types([head], i), canonical(head.value), ""):
        return None
    i += 1
    if t[i].value in {"<|", "$"} and i + 1 < stop and not scope.operator_override(t[i].value):
        return i + 1, stop
    return (i, stop) if n.pairs.get(i, i) + 1 == stop else None


def _initial(
    scopes: LocalScopes, binder: int, close: int
) -> tuple[Shape, tuple[int, int] | None] | None:
    n, t = scopes.n, scopes.t
    sep = _separator(t, binder)
    if sep is None or sep + 1 >= close:
        return None
    end = scopes.body_end(binder - 2, sep)
    if end is None:
        return None
    part = _payload(n, sep, min(close, end))
    if sep > binder + 2:
        typ = t[binder + 2 : sep]
        shape = input_shape(n.scope_at(binder), typ, n.visible_types(typ, binder))
        # An annotation belongs to the bound value, not the enclosing action.
        if shape:
            ordinary = t[sep].value == ":=" and part == (sep + 1, min(close, end))
            return shape, None if ordinary else part
        return None
    if part and 0 < part[1] - part[0] <= 512:
        start, stop = part
        term = t[start:stop]
        reader = LayoutReader(n.scope_at(start), n.visible_types(term, start))
        if shape := reader.result(term):
            return shape, None
    return None


def _origin(
    scopes: LocalScopes, i: int, close: int, known: dict[int, tuple[int, Shape]]
) -> Shape | None:
    binder = scopes.n.local_binder(scopes.t[i])
    if binder is None or binder not in known:
        return None
    if canonical(scopes.t[i].value) != canonical(scopes.t[binder].value):
        return None
    boundary, shape = known[binder]
    return shape if boundary == close else None


def _bounds(scopes: LocalScopes) -> Iterator[tuple[int, int]]:
    """Stay out of named call operands and record literals, even in braced loops."""
    bounds = [len(scopes.t)]
    for i in range(scopes.n.body, len(scopes.t)):
        while i >= bounds[-1]:
            bounds.pop()
        if i in scopes.n.pairs and not (scopes.t[i].value == "{" and scopes._word(i - 1) == "do"):
            bounds.append(scopes.n.pairs[i])
        yield i, bounds[-1]


def _action_ends(n: Projection) -> dict[int, int]:
    # Complete this traversal first. A later match arm or else terminates
    # the preceding action even if both share one physical line.
    actions = {i: b for i, b, start in statements(n.tokens, n.pairs, n.body) if start}
    return {i: block.stop for i, block in actions.items()}


def assignments(scopes: LocalScopes) -> Iterator[tuple[int, int, Shape]]:
    """Preserve a mutable value's layout at later assignments to its lexical binder."""
    t = scopes.t
    if not any(token.value == "mut" for token in t):
        return
    known: dict[int, tuple[int, Shape]] = {}
    ends = _action_ends(scopes.n)
    for i, close in _bounds(scopes):
        if (scopes._word(i - 1), t[i].value) == ("let", "mut"):
            if result := _initial(scopes, i + 1, close):
                shape, action = result
                known[i + 1] = close, shape
                if action:
                    yield action[0], action[1], shape
        elif _statement(t, i) and (shape := _origin(scopes, i, close, known)):
            limit = min(close, ends.get(i, close))
            end = scopes.body_end(i, i + 1)
            if end and (part := _payload(scopes.n, i + 1, min(end, limit))):
                yield part[0], part[1], shape


def update_start(t: list[Token], first: int, end: int) -> int:
    """Skip the source expression of an update, including grouped applications."""
    for i in outer_indices(t, first):
        if i >= end or t[i].value in {":=", ",", ";", "|"}:
            break
        if t[i].value == "with":
            return i + 1
    return first


def resolve_path(
    fields: dict[str, Parameter], key: str, expand: Callable[[Shape], tuple[Parameter, ...]]
) -> Parameter | None:
    """In `route.miles := n` the type of miles belongs to route."""
    if key in fields:
        return fields[key]
    path = components(key)
    slot = fields.get(canonical(next(path, "")))
    for depth, label in enumerate(path):
        if not slot or not slot.shape or depth >= 12:
            return None
        shape = slot.shape.named or slot.shape
        slot = next((v for v in expand(shape) if v.name == canonical(label)), None)
    return slot


def resolve_type(n: Projection, ref: FieldType) -> Shape | None:
    if isinstance(ref, Shape):
        return ref
    return n.props.shape(ref) if ref else None


def _supply(n: Projection, start: int, end: int, part: list[Token], shape: Shape) -> bool:
    """A wrapper must pass one contiguous original operand to its result."""
    if not part or len(part) >= end - start:
        return False
    pos = next((k for k in range(start, end) if n.tokens[k] is part[0]), end)
    if pos + len(part) > end or n.tokens[pos + len(part) - 1] is not part[-1]:
        return False
    n.argument(pos, pos + len(part), False, shape)
    return True


def _targets(
    n: Projection, first: int, end: int, candidates: Iterator[tuple[list[Token], FieldType]]
) -> bool:
    handled = False
    for part, ref in candidates:
        if layout := resolve_type(n, ref):
            handled |= _supply(n, first, end, part, layout)
    return handled


def _wrapper(n: Projection, first: int, end: int, shape: Shape) -> bool:
    if not 1 < end - first <= 512:
        return False
    t = n.tokens
    scope = n.scope_at(first)
    term = t[first:end]
    # Some syntax such as `.some` is resolved by the expected type. Ordinary
    # identifiers can instead select a local function with unrelated inputs.
    env = n.visible_types(term, first)
    handled = _targets(n, first, end, surrounding(scope, env, term, shape))
    if handled or term[0].value in {"let", "have"}:
        return handled
    handled = _targets(n, first, end, LayoutReader(scope, env).expected(term, shape))
    if handled or not shape.sequence:
        return handled
    owner, field = shape.sequence
    element = resolve_type(n, field)
    if not element:
        return False
    values = unwrapped(scope, env, term, owner)
    return len(values) == 1 and _supply(n, first, end, values[0], element)


def _receivers(n: Projection, start: int, stop: int) -> Iterator[tuple[int, int]]:
    """A trailing projection or pipe can consume the result of a complete application."""
    yield start, stop
    for i in group_indices(n.tokens, n.pairs, start, stop):
        word = n.tokens[i].value
        if word == "|>" and i > start:
            yield start, i
        elif word == "(" and i in n.pairs and n.pairs[i] < stop - 1:
            yield i + 1, n.pairs[i]


def inferred_operands(n: Projection, first: int, end: int, origins: Initializers) -> None:
    """A stored collection or a type argument can settle an unannotated input."""
    for a, b in _receivers(n, first, end):
        if not origins.relevant(a, b):
            continue
        term = n.tokens[a:b]
        reader = LayoutReader(n.scope_at(a), n.visible_types(term, a))
        if a > first and n.pairs.get(a - 1) == b:
            part, typ = annotated(n.tokens[a - 1 : b + 1])
            if typ and (shape := input_shape(reader.scope, typ, reader.env)):
                _supply(n, a, b, part, shape)
        if term[0].value in {"let", "have"} or any(t.value in {"fun", "λ"} for t in term):
            context = surrounding(reader.scope, reader.env, term, reader.result(term))
            _targets(n, a, b, context)
        _targets(n, a, b, reader.expected(term))


def _sequence(n: Projection, i: int, end: int, sequence: tuple[str, FieldType]) -> bool:
    """The element shape is local to each complete literal element."""
    name, ref = sequence
    shape = resolve_type(n, ref)
    if not shape:
        return False
    bracket = opener(n.tokens, i)
    if bracket >= end or n.tokens[bracket].value != "[" or n.pairs.get(bracket) != end - 1:
        return False
    marker = n.tokens[i].value if i < bracket else ""
    owner = literal_type(n.scope_at(i), marker)
    if not owner or owner.receiver_type != "_root_." + name:
        return False
    _elements(n, bracket + 1, end - 1, shape)
    return True


def _elements(n: Projection, start: int, stop: int, shape: Shape) -> None:
    for j in group_indices(n.tokens, n.pairs, start, stop) + [stop]:
        if j == stop or n.tokens[j].value == ",":
            n.argument(start, j, False, shape)
            start = j + 1


def _pair(n: Projection, i: int, end: int, shape: Shape) -> None:
    """A product with three or more entries associates to the right."""
    start = i + 1
    current: Shape | None = shape
    for k in group_indices(n.tokens, n.pairs, start, end - 1):
        if n.tokens[k].value != ",":
            continue
        if not current or not current.product:
            return
        left, right = current.field_types
        n.argument(start, k, False, resolve_type(n, left))
        current = resolve_type(n, right)
        start = k + 1
    if start != i + 1:
        n.argument(start, end - 1, False, current)


def body_type(n: Projection, shape: Shape | None, head: list[Token]) -> Shape | None:
    """Consume one result arrow per binder, including grouped parameters."""
    if not head or not shape:
        return shape
    params = lambda_binders(head)
    if not params:
        return None
    for _ in params:
        if not shape or not shape.callback:
            return None
        shape = resolve_type(n, shape.callback)
    return shape


def _local_call(n: Projection, first: int, end: int) -> tuple[int, Call] | None:
    term = n.tokens[first:end]
    if not (call := application(term)) or not call.args:
        return None
    head = next((t for t in term if t.kind == "ident" and canonical(t.value) == call.name), None)
    binder = n.local_binder(head) if head else None
    if binder is None or canonical(n.tokens[binder].value) != call.name:
        return None
    return binder, call


def project_local(origins: Initializers, first: int, end: int, shape: Shape) -> None:
    """A later, fully applied call can settle an anonymous result of a local helper."""
    n = origins.n
    if not origins.enabled or not 1 < end - first <= 96 or not shape.fields:
        return
    target = _local_call(n, first, end)
    if not target:
        return
    binder, call = target
    header: list[Token] = []
    if binder in origins.functions:
        header, (start, stop) = origins.functions[binder]
        if binder + len(header) + 2 != start:
            return  # A written return type has priority over the caller's expectation.
    elif binder in origins.sources:
        start, stop = origins.sources[binder]
    else:
        return
    if stop <= first and stop - start <= 96:
        body = returned_body(n.tokens[start:stop], header, call)
        if body:
            n.argument(*origins.products.span(body), False, shape)


def project_elements(n: Projection, i: int, end: int, shape: Shape) -> None:
    word = n.tokens[i].value
    if shape.sequence and _sequence(n, i, end, shape.sequence):
        return
    if word in {"(", "⟨"} and n.pairs.get(i) == end - 1:
        if shape.product:
            _pair(n, i, end, shape)
        return
    if shape.callback and word in {"fun", "λ"}:
        if offset := lambda_arrow(n.tokens[i + 1 : min(i + 97, end)]):
            result = body_type(n, shape, n.tokens[i + 1 : i + offset + 1])
            if result:
                n.argument(i + offset + 2, end, False, result)
        return
    if word not in {"if", "bif", "by", "match", "fun", "λ", "do", "show", "return"}:
        _wrapper(n, i, end, shape)
