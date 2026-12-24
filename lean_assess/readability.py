"""Style and conciseness heuristics operate exclusively on projected token streams."""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterator

from .catalog import module_key
from .evidence import Emitter, context, digest
from .identifiers import canonical
from .lexer import CLOSE
from .model import Token, Unit
from .operations import OPERATIONS, SYNTAX
from .syntax import META, TYPES, outer_indices


def decisions(u: Unit) -> int:
    if u.kind in META | TYPES:
        return 0
    return sum(
        t.value in {"if", "bif", "unless", "for", "while", "catch", "||", "&&", "|"} for t in u.body
    )


def _parameters(u: Unit) -> Iterator[Token]:
    header = u.header
    for i in outer_indices(header):
        if header[i].value == ":":
            break
        if header[i].value == "(":
            for j in range(i + 1, len(header)):
                if header[j].kind != "ident":
                    break
                yield header[j]


def parameters(out: Emitter, u: Unit) -> int:
    params = list(_parameters(u))
    unused = out.program.semantic.unused_data_binders
    if not unused or not u.body or not u.semantic or u.keyword.start in out.incomplete:
        return len(params)
    for t in params:
        if t.start in unused and not canonical(t.value).startswith("_"):
            out.add("CLR006", t, f"The elaborated program does not use the parameter {t.value}.", u)
    return len(params)


def _limits(out: Emitter, u: Unit, branches: int, args: int) -> None:
    p = out.policy
    if branches > p.decisions:
        out.add(
            "CLR003", u.keyword, f"{branches} decisions or alternatives (limit {p.decisions}).", u
        )
    if u.lines > p.declaration_lines:
        out.add("CLR004", u.keyword, f"{u.lines} program lines (limit {p.declaration_lines}).", u)
    if args > p.parameters:
        out.add("CLR005", u.keyword, f"{args} explicit parameters (limit {p.parameters}).", u)
    if u.public and not u.documented and u.kind not in {"instance", "example"}:
        out.add(
            "CLR001", u.keyword, "No documentation comment precedes this public declaration.", u
        )
    if u.public and not u.signature and u.kind in {"def", "abbrev"}:
        out.add("CLR002", u.keyword, "The caller must infer the result type from the body.", u)


_ARM_END = CLOSE.keys() | {",", "|", "then", "else"}
_UNFINISHED = SYNTAX.keys() | {"_"}
_KEEP_TEST = _UNFINISHED | {"←", "<-", "do"}


def _atomic(t: Token) -> bool:
    return t.kind in {"ident", "number", "literal"} and t.value not in _UNFINISHED


def _simple_results(tokens: list[Token], start: int, then: int) -> bool:
    """Exclude branch binders, incomplete terms and longer expressions."""
    if then <= start + 1 or then + 3 >= len(tokens):
        return False
    if tokens[start + 1].value == "let" or tokens[start + 2].value == ":":
        return False
    if tokens[then + 2].value != "else":
        return False
    if then + 4 == len(tokens):
        return True
    after = tokens[then + 4].value
    # In a do statement the semicolon can continue the else arm. The
    # initializer of a let instead ends at the following semicolon.
    if after == ";":
        return start > 0 and tokens[start - 1].value == ":="
    return after in _ARM_END


def _plain_branches(tokens: list[Token], operations: dict[int, str]) -> Iterator[tuple[Token, int]]:
    """Pair each then with its own if or bif, including a conditional inside the test."""
    conditions: list[int] = []
    keep = -1
    for i, t in enumerate(tokens):
        if t.value in {"if", "bif"}:
            conditions.append(i)
        elif t.value == "then" and conditions:
            start = conditions.pop()
            if start > keep and _simple_results(tokens, start, i):
                yield tokens[start], i
        elif conditions and (
            t.value in _KEEP_TEST
            or operations.get(t.start, "") in OPERATIONS
            or t.index_bang(tokens[i - 1].value)
        ):
            # A nested action, failure or trace may be observable even if the
            # arms agree. Mark all enclosing tests without rescanning them.
            keep = i


def _continues(u: Unit, tokens: list[Token], index: int) -> bool:
    """An excluded argument can still turn the visible name into a call."""
    pos = bisect_left(u.excluded, (tokens[index].end,))
    if pos == len(u.excluded):
        return False
    return index + 1 == len(tokens) or u.excluded[pos][0] < tokens[index + 1].start


def _branches(out: Emitter, u: Unit, tokens: list[Token]) -> None:
    operations = out.program.operations
    for start, i in _plain_branches(tokens, operations):
        if _continues(u, tokens, i + 1) or _continues(u, tokens, i + 3):
            continue
        yes, no = tokens[i + 1], tokens[i + 3]
        # A quotation can contain a complete document. Its projected
        # token no longer includes the text that distinguishes the arms.
        if yes.omits_document or no.omits_document:
            continue
        # v1.15 anchored these diagnostics at 'then'. Preserve that context
        # for comparisons while directing the editor to the expression start.
        if operations.get(yes.start) == "Bool.true" and operations.get(no.start) == "Bool.false":
            code, message = "CON001", "The two results are true and false."
        elif yes.value == no.value and _atomic(yes):
            code, message = "CON005", "Both arms return the same atomic expression."
        else:
            continue
        out.add(code, start, message, u, anchor=context(u, tokens[i].start))


def _intervening_terms(body: list[Token]) -> bool:
    return any(
        t.value == ";" or (t.line > body[0].line and t.column <= body[0].column) for t in body[3:-2]
    )


def _bindings(out: Emitter, u: Unit, body: list[Token]) -> None:
    if len(body) == 2 and out.program.operations.get(body[0].start) == "id" and _atomic(body[1]):
        out.add("CON006", body[0], "The complete body applies id.", u)
    if len(body) < 5 or body[0].value != "let" or body[2].value != ":=":
        return
    if body[1].value != body[-1].value or _intervening_terms(body):
        return
    if body[-2].value == ";" or (
        body[-2].line < body[-1].line and body[-1].column <= body[0].column
    ):
        out.add("CON002", body[0], "This binding is returned immediately.", u)


def _duplicates(out: Emitter, u: Unit, bodies: dict[str, Unit]) -> None:
    if len(u.body) < out.policy.duplicate_tokens or u.kind not in {"def", "abbrev"}:
        return
    if u.has_document:
        return  # The omitted text could distinguish otherwise identical expressions.
    key = digest([t.value for t in u.body])
    if key in bodies:
        first = bodies[key]
        out.add(
            "CON003",
            u.keyword,
            f"Same {len(u.body)}-token body as {first.name} on line {first.keyword.line}.",
            u,
            anchor=key,
        )
    else:
        bodies[key] = u


def _imports(out: Emitter) -> None:
    seen = {}
    for t in out.program.imports:
        key = module_key(t.value) or t.value, out.program.import_forms[t.start]
        if key in seen:
            out.add("CON004", t, f"{t.value} already imported at line {seen[key]}.", anchor=t.value)
        seen[key] = t.line


def check_readability(out: Emitter) -> list[dict]:
    bodies: dict[str, Unit] = {}
    rows = []
    if out.program.units:
        _imports(out)
    for u in out.program.units:
        branches, args = decisions(u), parameters(out, u)
        _limits(out, u, branches, args)
        if u.kind not in META | TYPES:
            body = u.body
            if body and not _continues(u, body, len(body) - 1):
                _bindings(out, u, body)
            _branches(out, u, body)
            _duplicates(out, u, bodies)
        rows.append(
            {
                "name": u.name,
                "kind": u.kind,
                "line": u.keyword.line,
                **({"prefix_line": u.tokens[0].line} if u.tokens[0].line < u.keyword.line else {}),
                "end_line": out.program.source.at(u.tokens[-1].end - 1)[0],
                "program_lines": u.lines,
                "decisions": branches,
                "parameters": args,
                "public": u.public,
                "documented": u.documented,
                "semantic": u.semantic,
            }
        )
    return rows
