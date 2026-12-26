"""Several Lean tactics are valid identifiers in ordinary programs."""

from __future__ import annotations

from collections.abc import Iterator

from .model import CLOSE, Token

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


def _enclosing(tokens: list[Token], i: int) -> Iterator[int]:
    """Walk backwards over a short prefix, skipping completed argument groups."""
    pending: list[str] = []
    for j in range(i - 1, max(-1, i - 97), -1):
        word = tokens[j].value
        if word in CLOSE:
            pending.append(CLOSE[word])
        elif not pending:
            yield j
        elif word == pending[-1]:
            pending.pop()


def _in_tactics(tokens: list[Token], i: int, *, aligned: bool = False) -> bool:
    # A new line to the left of the first tactic leaves that block. Continue
    # outwards: a completed local proof can itself be inside a tactic.
    column = tokens[i].column
    for j in _enclosing(tokens, i):
        word = tokens[j].value
        first = tokens[j + 1]
        # _enclosing yields a brace only while its group is still open. A
        # closed braced proof doesn't own a following semicolon or tactic.
        if word == "{" and j and tokens[j - 1].value in {"by", "do", "decreasing_by"}:
            return tokens[j - 1].value != "do"
        if (
            word in {"by", "finally", "decreasing_by", "do", "<;>", "·"}
            and first.value != "{"
            and (first.line == tokens[i].line or first.column <= column)
        ):
            # An indented operand of "exact f" is an argument to f.
            # A following tactic starts back at the block's own column.
            return word != "do" and (not aligned or first.column == tokens[i].column)
        if tokens[j].line < first.line:
            column = min(column, first.column)
    return False


def tactic_head(tokens: list[Token], i: int) -> bool:
    """Only an actual tactic can introduce local binders and goal labels."""
    if i <= 0 or tokens[i].value not in TACTIC_NAMES:
        return False
    previous = tokens[i - 1]
    if previous.value in {"let", "have", "fun", "λ", "exact", "return", "(", ":=", ".", "`"}:
        return False
    if tokens[i].value in GOAL_CASES:
        return _goal_header(tokens, i) and _in_tactics(tokens, i)
    if previous.value in {"by", "<;>", "·"}:
        return True
    if previous.line == tokens[i].line and previous.value not in {";", "|", "{", "=>"}:
        return False
    return _in_tactics(tokens, i)


# At a sequence boundary these spellings can start tactics. In an
# expression such as "exact cases 3" only the first word is a tactic.
STEPS = {
    "cases",
    "induction",
    "exact",
    "refine",
    "apply",
    "first",
    "simp",
    "simpa",
    "rw",
    "rfl",
    "decide",
    "constructor",
    "change",
    "revert",
    "assumption",
    "trivial",
    "unfold",
    "generalize",
    "skip",
    "solve",
}


# Prefixes which take a tactic sequence. When the same word occurs
# after a term-taking tactic (for example `exact (focus n)`), it is a name.
_WRAPPERS = {
    "all_goals",
    "any_goals",
    "focus",
    "fail_if_success",
    "with_reducible",
    "with_reducible_and_instances",
    "with_implicit",
    "with_unfolding_all",
    "with_unfolding_none",
    "try",
    "repeat",
    "repeat'",
    "repeat1'",
    "show_term",
}
STEPS.update(_WRAPPERS)
_PREFIXES = _WRAPPERS | {"("}


def _continuation(tokens: list[Token], i: int, starters: set[str]) -> bool:
    """Look for a tactic's branch marker, stopping at an ordinary match or lambda."""
    for j in _enclosing(tokens, i):
        word = tokens[j].value
        if word in starters:
            return _in_tactics(tokens, j)
        if word in {"match", "with", "fun", "λ", "by", "let", "do", ":=", "(", "{"}:
            return False
    return False


def tactic_command(tokens: list[Token], i: int) -> bool:
    """Distinguish a tactic invocation from a reference to a program of the same name."""
    if not i or tokens[i].kind != "ident":
        return False
    start = i
    while start > max(0, i - 96) and tokens[start - 1].value in _PREFIXES:
        start -= 1
    if start and (start < i or tokens[i].value in STEPS):
        return _at_boundary(tokens, start)
    return tokens[i - 1].value in {"by", "<;>", "decreasing_by"} or tactic_head(tokens, i)


def _at_boundary(tokens: list[Token], i: int) -> bool:
    prev = tokens[i - 1]
    if prev.value in {"by", "<;>", "decreasing_by"}:
        return True
    if prev.value == "=>":
        return _continuation(tokens, i, GOAL_CASES)
    if prev.value == "|":
        return _continuation(tokens, i, {"first", "solve"})
    return _sequence_step(tokens, i)


def _sequence_step(tokens: list[Token], i: int) -> bool:
    """Separate a focused goal or new tactic from an indented operand."""
    prev = tokens[i - 1]
    if prev.value == "·" and i > 1 and tokens[i - 2].value == "(":
        return False
    if prev.value in {";", "·", "{"}:
        return _in_tactics(tokens, i)
    if prev.line == tokens[i].line or prev.value in {
        "exact",
        "refine",
        "apply",
        "(",
        "let",
        ":=",
        ".",
    }:
        return False
    return _in_tactics(tokens, i, aligned=True)
