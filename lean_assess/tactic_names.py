"""Several Lean tactics are valid identifiers in ordinary programs."""

from __future__ import annotations

from .model import Token

INTRODUCTIONS = {"intro", "rintro", "rename_i", "next"}
GOAL_CASES = {"case", "case'", "next"}
TACTIC_NAMES = GOAL_CASES | INTRODUCTIONS | {"obtain", "rcases"}


def _goal_header(tokens: list[Token], start: int) -> bool:
    """The goal tag and names end at the tactic's own arrow."""
    for t in tokens[start + 1 : start + 97]:
        if t.value == "=>":
            return True
        if t.kind != "ident" and t.value not in {"|", "_"}:
            break
        if t.value in {"let", "fun", "λ", "if", "match", "with", "do"}:
            break
        if t.line > tokens[start].line and t.column <= tokens[start].column:
            break
    return False


def tactic_head(tokens: list[Token], i: int) -> bool:
    """Only an actual tactic can introduce local binders and goal labels."""
    if i <= 0 or tokens[i].value not in TACTIC_NAMES:
        return False
    previous = tokens[i - 1]
    if previous.value in {"let", "have", "fun", "λ", "exact", "return", "(", ":=", ".", "`"}:
        return False
    if tokens[i].value in GOAL_CASES:
        return _goal_header(tokens, i)
    if previous.value in {"by", "<;>", "·"}:
        return True
    if previous.line == tokens[i].line and previous.value not in {";", "|", "{", "=>"}:
        return False
    for j in range(i - 1, max(-1, i - 97), -1):
        if tokens[j].value in {"by", "finally", "decreasing_by", "<;>", "·"}:
            return True
        if tokens[j].value == "do":
            break
    return False
