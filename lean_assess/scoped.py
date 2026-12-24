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
_CONTINUE = OPERAND_PREFIX | {
    "do",
    "if",
    "match",
    "return",
    "show",
    "try",
    "unless",
    "until",
    "while",
}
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
    """Use the same expression boundary for local scopes and document terms."""
    next_scope = -1
    for i, token in enumerate(tokens):
        if not i or token.value not in _WRAPPERS or token.kind != "ident":
            continue
        end = _scope_end(tokens, i)
        if end is None or (i != next_scope and _terminal_command(tokens, i)):
            continue
        # Keep the scope and its operand together. Marking the final
        # 'in' keeps legal names like constant from starting a command.
        # Preserve the lexical kind used in saved move comparisons.
        tokens[i] = replace(token, continues_expression=True)
        tokens[end] = replace(tokens[end], continues_expression=True)
        next_scope = end + 1


def _wrappers(tokens: list[Token], head: int, previous: int = -1) -> list[int]:
    """Collect immediate wrappers, from the inner scope outwards."""
    result = []
    while head > previous + 1 and tokens[head - 1].value == "in":
        i = head - 2
        while i > previous and tokens[i].value not in {"open", "set_option", "in", ":="}:
            i -= 1
        if i <= previous or tokens[i].value not in _WRAPPERS:
            break
        result.append(i)
        head = i
    return result


def _needs_operand(tokens: list[Token], first: int) -> bool:
    """Is the token just before this scope a prefix or infix operator?"""
    if not first:
        return False
    previous = tokens[first - 1]
    # Lean.Parser.Term.declName has a single keyword. By contrast
    # Init.Tactics.solveByElim accepts a separate optional star.
    # Preserve the original tokens for saved comparison identities.
    if first >= 2:
        name = tokens[first - 2]
        if name.value == "decl_name" and previous.value == "%" and name.end == previous.start:
            return False
        if name.value == "solve_by_elim" and previous.value == "*":
            return False
    return previous.value in _CONTINUE


def command_scopes(tokens: list[Token], start: int, previous: int) -> list[int]:
    """Separate scopes introducing a declaration from the preceding program.

    Even an indented scope or one sharing a line with a value can
    introduce a fresh command. A required but missing operand still
    belongs to the incomplete expression on its left.
    """
    wrappers = _wrappers(tokens, start, previous)
    if wrappers and _needs_operand(tokens, wrappers[-1]):
        return []
    wrappers.reverse()
    return wrappers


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
    """Can the outermost wrapper begin a new command here?"""
    if not first:
        return True
    previous = tokens[first - 1]
    if previous.value == "in":
        return True
    if previous.line == tokens[first].line or _needs_operand(tokens, first):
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
