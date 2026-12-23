"""Program correctness and review boundaries, informed by optional Lean diagnostics."""

from __future__ import annotations

from bisect import bisect_right

from .evidence import Emitter, context, digest
from .identifiers import canonical
from .lexer import CLOSE, OPEN
from .literals import check_literals
from .model import Program, Token, Unit, contains, merge_spans
from .notation import Notation
from .syntax import ACTIONS, META

DANGEROUS = {
    "unsafeCast": "SEC002",
    "unsafeIO": "SEC002",
    "unsafeBaseIO": "SEC002",
    "unsafeEIO": "SEC002",
    "IO.ofExceptUnsafe": "SEC002",
    "IO.Process.spawn": "SEC004",
    "IO.Process.output": "SEC004",
    "IO.Process.run": "SEC004",
    "IO.Process.Child.spawn": "SEC004",
    "IO.Process.exec": "SEC004",
    "IO.Process.exit": "COR002",
    "IO.FS.removeFile": "SEC007",
    "IO.FS.removeDir": "SEC007",
    "IO.FS.removeDirAll": "SEC007",
    "Lean.loadPlugin": "SEC008",
    "Lean.loadDynlib": "SEC008",
    "loadDynlib": "SEC008",
    "sorry": "COR001",
    "admit": "COR001",
    "sorryAx": "COR001",
    "panic!": "COR002",
    "panic": "COR002",
    "unreachable!": "COR002",
    "dbg_trace": "CLR007",
    "dbgTrace": "CLR007",
    "dbgTraceIfShared": "CLR007",
}
PARTIAL = {"get!", "head!", "tail!", "back!", "pop!", "min!", "max!", "find!", "getElem!"}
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
    elif u.tokens[-1].value in {":=", "=>", "then", "else", "by"}:
        out.add("COR005", u.tokens[-1], "An expression is missing after this token.", u)


def _occurrence(t: Token, prev: str) -> str | None:
    if t.kind == "literal" or prev in {"`", "«"}:
        return None
    name = canonical(t.value).removeprefix("_root_.")
    # Quoted identifiers named after syntax are ordinary references.
    if "«" in t.value and name in {"sorry", "admit", "panic!", "unreachable!", "dbg_trace"}:
        return None
    if name.rsplit(".", 1)[-1] in PARTIAL or (t.value == "!" and prev == "]"):
        return "COR003"
    return DANGEROUS.get(name)


def _body(out: Emitter, u: Unit) -> None:
    prev = ""
    depth = 0
    default = 0
    for t in u.header:
        depth += int(t.value in OPEN) - int(t.value in CLOSE)
        if t.value == ":=" and depth > 0:
            default = depth
        elif depth < default:
            default = 0
        if default and (code := _occurrence(t, prev)):
            out.add(code, t, f"Found {t.value} in a default argument.", u)
        prev = t.value
    for t in u.body:
        if code := _occurrence(t, prev):
            out.add(code, t, f"Found {t.value} in the implementation.", u)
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
    excluded = merge_spans(p.proofs + p.embedded)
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
