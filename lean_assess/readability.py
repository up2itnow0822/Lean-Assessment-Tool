"""Style and conciseness heuristics operate exclusively on projected token streams."""

from __future__ import annotations

from collections.abc import Iterator

from .catalog import module_key
from .evidence import Emitter, digest
from .identifiers import canonical, first_component
from .model import Token, Unit
from .syntax import META, TYPES, outer_indices


def decisions(u: Unit) -> int:
    if u.kind in META | TYPES:
        return 0
    return sum(
        t.value in {"if", "unless", "for", "while", "catch", "||", "&&", "|"} for t in u.body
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
    sem = out.program.semantic
    if not sem.data_binders or not u.body or u.kind not in {"def", "abbrev", "instance", "example"}:
        return len(params)
    # Compute uses after projection. Using a parameter only in a proof must
    # neither create nor remove an observation on the program.
    last = {first_component(canonical(t.value)): t.start for t in u.tokens if t.kind == "ident"}
    for t in params:
        name = canonical(t.value)
        if t.start in sem.data_binders and not name.startswith("_") and last.get(name) == t.start:
            out.add(
                "CLR006", t, f"No explicit program reference follows the parameter {t.value}.", u
            )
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


def _plain_branches(tokens: list[Token]) -> Iterator[int]:
    conditions = []
    for i in range(len(tokens) - 3):
        if tokens[i].value == "if":
            conditions.append(tokens[i + 1].value == "let" or tokens[i + 2].value == ":")
        if tokens[i].value != "then" or not conditions:
            continue
        if conditions.pop() or tokens[i + 2].value != "else":
            continue
        yield i


def _branches(out: Emitter, u: Unit, tokens: list[Token]) -> None:
    for i in _plain_branches(tokens):
        yes, no = tokens[i + 1], tokens[i + 3]
        if i + 4 < len(tokens) and tokens[i + 4].value not in {")", "}", "]", ",", ";", "|"}:
            continue
        if yes.value == "true" and no.value == "false":
            out.add("CON001", tokens[i], "The two results are true and false.", u)
        elif yes.value == no.value and yes.kind in {"ident", "number", "literal"}:
            out.add("CON005", tokens[i], "Both arms return the same atomic expression.", u)


def _intervening_terms(body: list[Token]) -> bool:
    return any(
        t.value == ";" or (t.line > body[0].line and t.column <= body[0].column) for t in body[3:-2]
    )


def _bindings(out: Emitter, u: Unit, body: list[Token]) -> None:
    if len(body) == 2 and body[0].value == "id" and body[1].kind in {"ident", "number", "literal"}:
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
            _bindings(out, u, u.body)
            _branches(out, u, u.body)
            _duplicates(out, u, bodies)
        rows.append(
            {
                "name": u.name,
                "kind": u.kind,
                "line": u.keyword.line,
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
