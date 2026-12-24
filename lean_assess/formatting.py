"""Check only visible program tokens. Ignore strings, comments and proof whitespace."""

from __future__ import annotations

from bisect import bisect_right

from .evidence import DIRECTION, Emitter
from .model import DOCUMENT, Token, Unit, contains, merge_spans
from .syntax import META


def _operators(out: Emitter, unit: Unit) -> None:
    if unit.kind in META:
        return
    tokens = unit.tokens
    for i in range(1, len(tokens) - 1):
        prev, t, nxt = tokens[i - 1 : i + 2]
        if t.value == ":" and (nxt.value == ")" or prev.value in {"+", "-", "$", "%", "."}):
            continue
        if t.value in {":", ":="} and (prev.end == t.start or t.end == nxt.start):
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


def check_layout(out: Emitter) -> None:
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
