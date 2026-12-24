"""Check only visible program tokens. Ignore strings, comments and proof whitespace."""

from __future__ import annotations

from bisect import bisect_right

from .evidence import DIRECTION, Emitter
from .model import DOCUMENT, Token, Unit, contains, merge_spans
from .syntax import META


def _spaced_operator(prev: Token, t: Token, nxt: Token) -> bool:
    """The colon in a notation atom is part of the spelling."""
    if t.value == ":":
        return (
            not t.operator_colon
            and nxt.value != ")"
            and prev.value not in {"+", "-", "$", "%", "."}
        )
    return t.value == ":="


def _operators(out: Emitter, unit: Unit) -> None:
    if unit.kind in META:
        return
    tokens = unit.tokens
    for i in range(1, len(tokens) - 1):
        prev, t, nxt = tokens[i - 1 : i + 2]
        if _spaced_operator(prev, t, nxt) and (prev.end == t.start or t.end == nxt.start):
            out.add("FMT004", t, f"Space is missing next to {t.value}.", unit)
        if t.value in {",", ";"} and t.end == nxt.start and nxt.value not in {"]", ")", "}"}:
            out.add("FMT005", t, f"No space follows {t.value}.", unit)


def _tabs(out: Emitter, unit: Unit, tokens: list[Token]) -> None:
    src = out.program.source
    previous = src.starts[tokens[0].line - 1]
    for t in tokens:
        space = src.text[previous : t.start]
        if "\t" in space and space.isspace():
            out.add("FMT002", previous + space.index("\t"), "A tab occurs between tokens.", unit)
            return
        previous = t.end


def _ordinary(unit: Unit) -> bool:
    return (
        unit.kind in {"def", "abbrev"}
        and unit.name_token is not None
        and unit.tokens[0].column == 1
        and not unit.has_document
    )


def _indent(out: Emitter, unit: Unit) -> None:
    i = unit.body_index
    if not 0 < i < len(unit.tokens):
        return
    assign, first = unit.tokens[i - 1 : i + 1]
    if (
        assign.value != ":="
        or assign.line != unit.keyword.line
        or unit.tokens[0].line != unit.keyword.line
        or first.line != assign.line + 1
        or first.column < 9
    ):
        return
    src = out.program.source
    # A proof inside a term can span lines without adding program lines.
    end = unit.tokens[-1].end - 1
    erased = sum(
        src.at(b)[0] - src.at(a)[0] for a, b in unit.excluded if first.start < a and b <= end
    )
    if src.at(end)[0] - erased != first.line:
        return
    if src.text[src.starts[first.line - 1] : first.start] == " " * (first.column - 1):
        out.add("FMT006", first, f"The body starts after {first.column - 1} spaces.", unit)


def _definition_layout(out: Emitter) -> None:
    prev: Unit | None = None
    src = out.program.source
    for unit in out.program.units:
        if not _ordinary(unit):
            prev = None
            continue
        _indent(out, unit)
        if prev is not None:
            start, end = prev.tokens[-1].end, unit.tokens[0].start
            if prev.excluded:
                # A final explicit proof argument belongs to the preceding call.
                start = max(start, prev.excluded[-1][1])
            # Count only actual whitespace. A projected proof, #guard or
            # intervening explanation is never a blank line.
            gap = src.text[start:end]
            blanks = gap.count("\n") - 1
            if blanks >= 4 and gap.isspace():
                out.add(
                    "FMT007", unit.keyword, f"{blanks} blank lines before this definition.", unit
                )
        prev = unit


def check_layout(out: Emitter) -> None:
    _definition_layout(out)
    src = out.program.source
    owners = {}
    for u in out.program.units:
        _operators(out, u)
        owners.update({t.line: u for t in u.tokens})
    excluded = merge_spans(out.program.proofs + out.program.embedded + out.program.documents)
    for line, tokens in out.by_line.items():
        unit = owners[line]
        start = src.starts[line - 1]
        last = tokens[-1]
        # Spaces right after a document opener already belong to the body.
        # A same-line paragraph must not change the measured header length.
        raw = src.text[start : last.end] if last.value == DOCUMENT else src.line(line)
        _tabs(out, unit, tokens)
        for match in DIRECTION.finditer(raw):
            point = start + match.start()
            if not contains(excluded, point):
                out.add("SEC006", point, f"U+{ord(match[0]):04X} on a program line.", unit)
        tail = src.text[last.end : start + len(raw)]
        if tail and tail.isspace():
            out.add("FMT001", last.end, f"{len(tail)} trailing whitespace character(s).", unit)
        # Do not grade line length across proof fragments or multiline literals.
        idx = bisect_right(excluded, start, key=lambda span: span[1])
        if idx < len(excluded) and excluded[idx][0] < start + len(raw):
            continue
        width = last.end - start
        if out.policy.line_length < width <= len(raw):
            out.add(
                "FMT003",
                start + out.policy.line_length,
                f"Program text reaches column {width} (limit {out.policy.line_length}).",
                unit,
            )
