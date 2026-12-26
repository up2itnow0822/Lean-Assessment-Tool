"""Structured diagnostics. Preserve source coordinates while keeping excerpts inert."""

from __future__ import annotations

import hashlib
import json
import re
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass, field, replace

from .identifiers import canonical
from .lexer import BOOL_LITERALS
from .model import Program, Token, Unit, report_words
from .policy import Policy
from .rules import RULES

CONTROLS = re.compile("[\\x00-\\x1f\\x7f-\\x9f\\u061c\\u200e\\u200f\\u202a-\\u202e\\u2066-\\u2069]")
DIRECTION = re.compile("[\\u061c\\u200e\\u200f\\u202a-\\u202e\\u2066-\\u2069]")


MAX_FILE_FINDINGS = 20_000


def check_file_count(path: str, count: int) -> None:
    if count > MAX_FILE_FINDINGS:
        raise ValueError(f"Too many findings in {path} (limit {MAX_FILE_FINDINGS:,})")


def visible(value: str) -> str:
    return CONTROLS.sub(lambda m: f"\\u{ord(m[0]):04x}", value)


def digest(parts: list) -> str:
    return hashlib.sha256(json.dumps(parts, ensure_ascii=False).encode()).hexdigest()[:32]


def _display_token(t: Token) -> Token:
    if t.kind in {"literal", "number"} or t.value.removeprefix("_root_.") in BOOL_LITERALS:
        return replace(t, kind="literal", value="…")
    return t


def excerpt(tokens: list[Token]) -> str:
    # Mask before joining adjacent symbols. Otherwise a prefix like 円 can
    # absorb a number or Boolean into a name. Leave Unit.words unchanged.
    words = report_words([_display_token(t) for t in tokens])
    return visible(" ".join(t.value for t in words)[:180])


def context(unit: Unit | None, point: int) -> str:
    """Ignore physical line breaks and all erased proof tokens in finding identity."""
    if unit is None:
        return ""
    index = bisect_left(unit.words, point, key=lambda t: t.start)
    # Preserve the original identity for baselines. Only its digest enters the report.
    nearby = unit.words[max(0, index - 3) : index + 4]
    return visible(" ".join("…" if t.kind == "literal" else t.value for t in nearby)[:180])


def _program_digest(unit: Unit) -> str:
    """Use the entire projected declaration. A changed literal must break a match."""
    name = canonical(unit.name)
    parts = [(t.kind, name if t == unit.name_token else t.value) for t in unit.words]
    return digest(["projected-declaration-v1", name, unit.kind, unit.public, parts])


@dataclass
class Emitter:
    program: Program
    policy: Policy
    findings: list[dict] = field(default_factory=list)
    counts: Counter = field(default_factory=Counter)
    program_keys: dict[int, str] = field(default_factory=dict)
    by_line: dict[int, list[Token]] = field(default_factory=lambda: defaultdict(list))
    snippets: dict[int, str] = field(default_factory=dict)
    incomplete: set[int] = field(default_factory=set)
    unconfirmed_checks: list[list[int]] = field(default_factory=list)

    def __post_init__(self):
        for unit in self.program.units:
            for t in unit.tokens:
                self.by_line[t.line].append(t)

    def add(
        self,
        code: str,
        where: Token | int,
        detail: str,
        unit: Unit | None = None,
        *,
        anchor: str = "",
        compiler: bool = False,
    ) -> None:
        # Missing or rejected program code cannot establish parameter non-use.
        # This evidence boundary is independent of the display policy.
        if unit is not None and code in {"COR001", "COR005", "COR006"}:
            self.incomplete.add(unit.keyword.start)
        if code in self.policy.ignore:
            return
        source = self.program.source
        check_file_count(source.path, len(self.findings) + 1)
        offset = where.start if isinstance(where, Token) else where
        line, column = source.at(offset)
        length = where.end - offset if isinstance(where, Token) else 1
        label = unit.name if unit else "<module>"
        if line not in self.snippets:
            self.snippets[line] = excerpt(self.by_line.get(line, []))
        key = digest([source.path, code, label, anchor or context(unit, offset)])
        self.counts[key] += 1
        place = {
            "path": source.path,
            "line": line,
            "column": column,
            "end_column": max(column + 1, min(column + length, len(source.line(line)) + 1)),
            "declaration": visible(label),
            "excerpt": "#guard …" if code == "COR011" else self.snippets[line],
        }
        fingerprint = digest([key, self.counts[key]])
        finding = observation(code, place, detail, fingerprint, compiler=compiler)
        if unit and self._linkable(unit, code, line, offset):
            finding["move_key"] = self._move_key(unit, offset, finding)
        self.findings.append(finding)

    def _linkable(self, unit: Unit, code: str, line: int, offset: int) -> bool:
        # Assertions, anonymous instances and examples have no declaration name.
        if unit.name_token is None or unit.has_document:
            return False
        # Lean can locate a missing expression in whitespace after the declaration.
        # Keep the diagnostic, but a link needs a point inside its recorded lines.
        source = self.program.source
        if line > source.at(unit.tokens[-1].end - 1)[0]:
            return False
        if code == "FMT007":
            # The surrounding gap belongs to the file, not to the moved declaration.
            return False
        if code == "SEC006":
            # A direction control in a comment or another unit is not part of this digest.
            i = bisect_right(unit.tokens, offset, key=lambda t: t.start)
            return i > 0 and offset < unit.tokens[i - 1].end
        if code not in {"FMT002", "FMT003"}:
            return True
        # Line checks keep the final owner for the original fingerprint. A preceding
        # command, comment or multiline string may have contributed to this warning.
        first = self.by_line[line][0]
        if first.start < unit.tokens[0].start:
            return False
        return not source.text[source.starts[line - 1] : first.start].strip()

    def _move_key(self, unit: Unit, offset: int, finding: dict) -> str:
        start = unit.keyword.start
        if start not in self.program_keys:
            self.program_keys[start] = _program_digest(unit)
        # A repeated rule can affect different expressions in the same declaration.
        slot = bisect_left(unit.words, offset, key=lambda t: t.start)
        return digest(
            [
                self.program_keys[start],
                slot,
                finding["rule"],
                finding["evidence"],
                finding["message"],
            ]
        )


def observation(
    code: str, place: dict, detail: str, fingerprint: str, *, compiler: bool = False
) -> dict:
    rule = RULES[code]
    return {
        **place,
        "rule": code,
        "dimension": rule.dimension,
        "title": rule.title,
        "severity": rule.severity,
        "confidence": rule.confidence,
        "message": visible(detail[:500]),
        "advice": rule.advice,
        "evidence": "compiler" if compiler or code in {"COR006", "COR007", "CLR006"} else "source",
        "fingerprint": fingerprint,
        "state": "observed",
    }
