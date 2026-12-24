"""Attach open ... in and set_option ... in to a command or expression."""

from __future__ import annotations

from dataclasses import replace

from .model import Token

_WRAPPERS = frozenset({"open", "set_option"})
# Required right operands of standard expressions. Do not infer roles
# for arbitrary user-defined notation or a completed application.
OPERAND_PREFIX = frozenset(
    {":=", "=>", "↦", "←", "<-", "<|", "|>", "$", "then", "else", "from", ":"}
    | {"#guard", "#eval", "#eval!", "run_cmd", "run_meta"}
    | {"+", "-", "*", "/", "%", "^", "++", "::", "<<<", ">>>", "|||", "&&&", "^^^"}
    | {"&&", "||", "∧", "∨", "=", "==", "!=", "≠", "<", ">", "≤", "≥", "<=", ">="}
    | {"→", "->", "↔", "∈", "∉", "∘"}
)
_CONTINUE = OPERAND_PREFIX | {"return", "pure", "exact", "do", "show", "unless", "try", "throw"}
_BINDINGS = frozenset({"let", "letI", "have", "haveI"})


def _scope_end(tokens: list[Token], start: int) -> int | None:
    # Stop at another wrapper even in incomplete input. The searches
    # for successive open or set_option tokens cannot overlap.
    for j in range(start + 1, len(tokens)):
        value = tokens[j].value
        if value == "in":
            return j
        if value in _WRAPPERS or value in {":=", "def", "theorem"} or value.startswith("#"):
            break
    return None


def mark_expression_scopes(tokens: list[Token]) -> None:
    """A required operand can start on the next line, even in column one."""
    next_scope = -1
    for i, token in enumerate(tokens):
        if not i or token.value not in _WRAPPERS or token.kind != "ident":
            continue
        if i != next_scope and tokens[i - 1].value not in OPERAND_PREFIX:
            continue
        if (end := _scope_end(tokens, i)) is not None:
            # A layout decision must not change the lexical token kind.
            # Move comparisons use that kind in previous release reports.
            tokens[i] = replace(token, continues_expression=True)
            tokens[end] = replace(tokens[end], continues_expression=True)
            next_scope = end + 1


def _wrappers(tokens: list[Token], head: int) -> list[int]:
    """Collect immediate wrappers, from the inner scope outwards."""
    result = []
    while head and tokens[head - 1].value == "in":
        i = head - 2
        while i >= 0 and tokens[i].value not in {"open", "set_option", "in", ":="}:
            i -= 1
        if i < 0 or tokens[i].value not in _WRAPPERS:
            break
        result.append(i)
        head = i
    return result


def empty_scope(tokens: list[Token]) -> bool:
    """A scoped prefix that consumes the rest of a declaration still needs a value."""
    return tokens[-1].value == "in" and bool(_wrappers(tokens, len(tokens)))


def _binding_body(tokens: list[Token], first: int) -> bool:
    # A let or have introduces a subsequent result at the same indentation.
    column = tokens[first].column
    for i in range(first - 1, -1, -1):
        if i and tokens[i].line == tokens[i - 1].line:
            continue
        if tokens[i].column <= column:
            return tokens[i].column == column and tokens[i].value in _BINDINGS
    return False


def _terminal_command(tokens: list[Token], first: int) -> bool:
    if not first:
        return True
    previous = tokens[first - 1]
    if previous.value == "in":
        return True
    if previous.line == tokens[first].line or previous.value in _CONTINUE:
        return False
    return not _binding_body(tokens, first)


def document_command(tokens: list[Token], head: int) -> bool:
    wrappers = _wrappers(tokens, head)
    marker = tokens[head].value
    first = wrappers[-1] if wrappers else head
    # Named documents are commands. Fenced verso forms are terms.
    # Only a terminal #doc can serve either role.
    command = marker == "#docs" or (marker == "#doc" and _terminal_command(tokens, first))
    for i in wrappers:
        if command:
            tokens[i] = replace(tokens[i], kind="doc_command")
        else:
            tokens[i] = replace(tokens[i], continues_expression=True)
    return command
