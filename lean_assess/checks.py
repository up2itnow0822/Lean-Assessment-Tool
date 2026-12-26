"""Program correctness and review boundaries, informed by optional Lean diagnostics."""

from __future__ import annotations

from bisect import bisect_right

from .evidence import Emitter, context, digest
from .identifiers import canonical
from .lexer import CLOSE, OPEN
from .literals import check_literals
from .model import Program, Token, Unit, contains, merge_spans
from .notation import Notation
from .operations import OPERATIONS, PARTIAL, SYNTAX
from .scoped import empty_scope
from .syntax import ACTIONS, FUN_ARROWS, META

MODIFIERS = {
    "partial": "COR004",
    "unsafe": "SEC001",
    "extern": "SEC003",
    "implemented_by": "SEC003",
    "export": "SEC003",
}


def _delimiters(out: Emitter, u: Unit, notation: Notation) -> None:
    stack: list[Token] = []
    for t in notation.ordinary(u.tokens):
        if t.value in OPEN:
            stack.append(t)
        elif t.value in CLOSE and (not stack or stack.pop().value != CLOSE[t.value]):
            out.add("COR005", t, f"Unexpected closing delimiter {t.value}.", u)
            return
    if stack:
        t = stack[-1]
        out.add("COR005", t, f"Opening {t.value} has no matching {OPEN[t.value]}.", u)


def _declaration(out: Emitter, u: Unit) -> None:
    for t in u.tokens:
        if t.start >= u.keyword.start:
            break
        if code := MODIFIERS.get(t.value):
            out.add(code, t, f"The declaration uses {t.value}.", u)
    if u.kind in ACTIONS:
        out.add("SEC005", u.keyword, f"{u.kind} runs outside normal function calls.", u)
    if u.kind in {"axiom", "constant"}:
        out.add("COR009", u.keyword, "No implementation is supplied for this value.", u)
    _incomplete(out, u)


def _incomplete(out: Emitter, u: Unit) -> None:
    if u.excluded or u.tokens[-1].value == "where":
        return
    if u.kind in {"def", "abbrev", "instance", "example"} and not u.body:
        out.add("COR005", u.keyword, "No implementation body was found.", u)
    elif (
        u.tokens[-1].value in FUN_ARROWS
        or u.tokens[-1].value in {":=", "then", "else", "by"}
        or empty_scope(u.tokens)
    ):
        out.add("COR005", u.tokens[-1], "An expression is missing after this token.", u)


def _occurrence(out: Emitter, u: Unit, t: Token, prev: str, where: str) -> None:
    if t.kind == "literal" or prev in {"`", "«"}:
        return
    operation = out.program.operations.get(t.start, "")
    code = SYNTAX.get(t.value) or OPERATIONS.get(operation)
    if t.index_bang(prev):
        code = "COR003"
    if code is None:
        return
    detail = f"Found {t.value} in {where}."
    if operation and operation not in PARTIAL and t.value != operation:
        detail = f"{t.value} refers to {operation} in {where}."
    native = out.program.semantic.references.get((t.start, t.end))
    out.add(code, t, detail, u, compiler=bool(native and native == operation))


def _body(out: Emitter, u: Unit) -> None:
    prev = ""
    for t in u.header:
        if t.start in out.program.signature_holes:
            _occurrence(out, u, t, prev, "a program argument in the signature")
        elif t.start in out.program.argument_defaults:
            _occurrence(out, u, t, prev, "a default argument")
        elif t.value in {"sorry", "admit"} and t.start in out.program.semantic.value_holes:
            # A tactic can solve several goals, including a mix of proofs
            # and data. Only report surviving tokens with a known data goal.
            out.add(
                "COR001",
                t,
                f"Lean found {t.value} under a data goal in the signature.",
                u,
                compiler=True,
            )
        prev = t.value
    for t in u.body:
        _occurrence(out, u, t, prev, "the implementation")
        prev = t.value


def _duplicate_names(out: Emitter) -> None:
    seen = {}
    for u in out.program.units:
        if u.name.startswith("<"):
            continue
        name = canonical(u.name)
        if name in seen:
            out.add("COR008", u.keyword, f"Also declared at line {seen[name]}.", u)
        else:
            seen[name] = u.keyword.line


def _generated_hole(out: Emitter, u: Unit) -> None:
    # Prefer a precise token or a more specific compiler error. A custom term
    # can elaborate to a placeholder with no corresponding token in this file.
    holes = out.program.semantic.program_holes
    if not holes or u.keyword.start in out.incomplete or not u.semantic:
        return
    if any(t.start in holes for t in u.header):
        out.add(
            "COR001",
            u.keyword,
            "Lean found a placeholder after elaboration. Check default values, arguments and macros used here.",
            u,
            compiler=True,
        )


def _diagnostic_code(msg: dict) -> str | None:
    # These whole-declaration diagnostics include proofs, even if the project
    # elevates warnings to errors. CLR006 and COR001 use program evidence.
    if msg["kind"] in {"linter.unusedVariables", "hasSorry"}:
        return None
    if msg["severity"] == "error":
        return "COR006"
    if msg["data"].startswith("unused variable"):
        return None
    if msg["kind"] == "linter.defProp" or msg.get("isSilent"):
        return None
    return "COR007"


def _diagnostic_detail(msg: dict, unit: Unit) -> str:
    text = msg["data"]
    if unit.excluded:
        # Compiler contexts can reprint erased hypotheses, including their names.
        # Preserve the unsolved data target. Keep other mixed diagnostics concise.
        if "⊢" in text:
            targets = [s.strip() for s in text.splitlines() if s.lstrip().startswith("⊢")]
            text = "Unsolved program goal. " + " ".join(targets)
        else:
            text = text.split("\n", 1)[0]
    return " ".join(text.split())


def _guard_at(program: Program, point: int) -> Unit | None:
    index = bisect_right(program.guards, point, key=lambda g: g.keyword.start) - 1
    if index < 0:
        return None
    guard = program.guards[index]
    end = program.semantic.guards[guard.keyword.start]
    if point < end:
        return guard
    # The parser locates a missing term at the end of the last token,
    # before a following command, or at EOF after trailing comments. Never
    # extend a completed check or a missing term inside a proof.
    if guard.keyword.start not in program.semantic.incomplete_guards:
        return None
    if (
        point in (end, len(program.source.text))
        and end not in program.semantic.incomplete_proof_ends
    ):
        return guard
    return None


def _assertion(out: Emitter, unit: Unit, msg: dict, reported: set[int]) -> None:
    # Elaboration can report both an expression error and a failure to evaluate
    # the recovered expression. A single check contributes at most one error.
    if unit.keyword.start in reported or _diagnostic_code(msg) != "COR006":
        return
    if msg["kind"].startswith("linter.") or msg.get("isSilent"):
        return
    reported.add(unit.keyword.start)
    detail = "Lean reported a program error in this #guard. Check the Boolean expression."
    if msg["data"].endswith("did not evaluate to `true`"):
        detail = "The #guard expression evaluated to false."
    # Lean's diagnostic can print inputs and even proof context. Only emit
    # fixed text. Match revisions by the projected expression, never the line.
    anchor = digest([t.value for t in unit.tokens])
    out.add("COR011", unit.keyword, detail, unit, anchor=anchor, compiler=True)


def _owner(program: Program, starts: list[int], point: int) -> Unit | None:
    index = bisect_right(starts, point) - 1
    if index < 0:
        return None
    unit = program.units[index]
    end = unit.tokens[-1].end
    if point < end:
        return unit
    # A missing term may be diagnosed just after its declaration. A message
    # attached to the next # command, e.g. #guard_msgs around a proof, cannot.
    text = program.source.text
    if text.startswith("#", point) or text[end:point].strip():
        return None
    return unit


def _unconfirmed_checks(out: Emitter, reported: set[int]) -> None:
    # Only original program tokens survive projection. In particular, a
    # recursive helper inside a proof cannot change the assessment.
    if not (pending := out.program.semantic.unresolved_recursions):
        return
    for check in out.program.guards:
        if check.keyword.start in reported:
            continue
        if any(t.start in pending for t in check.tokens):
            out.unconfirmed_checks.append([check.keyword.line, check.keyword.column])


def _diagnostics(out: Emitter) -> set[int]:
    """Emit compiler diagnostics and identify only the affected program declarations."""
    errors: set[int] = set()
    reported: set[int] = set()
    p = out.program
    excluded = merge_spans(p.proofs + p.embedded + p.documents)
    starts = [u.tokens[0].start for u in p.units]
    for msg in p.semantic.messages:
        pos = msg["pos"]
        point = p.source.offset(pos["line"], pos["column"])
        if contains(excluded, point):
            continue
        if guard := _guard_at(p, point):
            _assertion(out, guard, msg, reported)
            continue
        unit = _owner(p, starts, point)
        if unit is None:
            continue
        if code := _diagnostic_code(msg):
            if code == "COR006":
                errors.add(unit.keyword.start)
            detail = _diagnostic_detail(msg, unit)
            identity = msg["kind"] + " " + context(unit, point)
            out.add(code, point, detail, unit, anchor=identity)
    _unconfirmed_checks(out, reported)
    return errors


def check_safety(out: Emitter) -> None:
    for offset, error in out.program.errors:
        out.add("COR005", offset, error)
    # A user grammar can accept standalone punctuation as part of a custom token.
    # Only defer delimiter inference when Lean actually recognized this declaration.
    errors = _diagnostics(out)
    notation = Notation()
    for unit in out.program.units:
        if unit.kind == "syntax":
            notation.register(unit)
        _declaration(out, unit)
        if unit.kind not in META and (not unit.semantic or unit.keyword.start in errors):
            _delimiters(out, unit, notation)
        _body(out, unit)
        _generated_hole(out, unit)
    _duplicate_names(out)
    check_literals(out)
