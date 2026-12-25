"""Attach open ... in and set_option ... in to a command or expression."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import replace

from .model import CLOSE, OPEN, Token
from .term_starts import starts_term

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
    "!",
    "¬",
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
_BINDINGS = frozenset(
    {"let", "letI", "have", "haveI", "let_fun", "let_λ", "let_delayed", "let_tmp"}
)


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


def _chain(tokens: list[Token], i: int) -> list[tuple[int, int]]:
    """Walk each nested prefix just once, stopping at the final operand."""
    scopes = []
    while i < len(tokens) and tokens[i].value in _WRAPPERS and tokens[i].kind == "ident":
        if (end := _scope_end(tokens, i)) is None:
            break
        scopes.append((i, end))
        i = end + 1
    return scopes


def mark_expression_scopes(
    tokens: list[Token], starts_command: Callable[[list[Token], int], bool]
) -> None:
    """Distinguish commands and expressions on both sides of a scope.

    A return can stand alone. A mandatory operand cannot. An unknown
    word at command indentation may be the project's own command.
    """
    next_index = 0
    results: set[int] | None = None
    for i, token in enumerate(tokens):
        if i < next_index or token.value not in _WRAPPERS:
            continue
        if not (scopes := _chain(tokens, i)):
            continue
        next_index = scopes[-1][1] + 1
        command = next_index < len(tokens) and starts_command(tokens, next_index)
        if results is None:
            results = _binding_results(tokens)
        if not _expression_scope(tokens, i, command, results):
            continue
        for start, end in scopes:
            # Preserve the lexical kind used in saved move comparisons.
            tokens[start] = replace(tokens[start], continues_expression=True)
            # In a result type, `lemma n :=` can be a call followed by
            # the enclosing definition's assignment. Preserve that call.
            if not command or tokens[i - 1].value in {":", "→", "->"}:
                tokens[end] = replace(tokens[end], continues_expression=True)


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


def _in_tactic(tokens: list[Token], index: int) -> bool:
    # A term parameter can also be named solve_by_elim. Require a
    # nearby tactic block before interpreting '*' as a tactic suffix.
    for pos in range(index - 1, max(index - 257, -1), -1):
        word = tokens[pos].value
        if word == ":=" and (pos == index - 1 or tokens[pos].line == tokens[index].line):
            return False
        if word in {"by", "def", "theorem", "do", "return", "exact"}:
            return word == "by"
    return False


def _postfix(tokens: list[Token], first: int, command: bool) -> bool:
    """Recognize suffixes without changing saved token identities."""
    if first < 2:
        return False
    name, op = tokens[first - 2], tokens[first - 1]
    if op.index_bang(name.value):
        return True
    # Lean.Parser.Term.declName is a single keyword.
    if name.value == "decl_name" and op.value == "%":
        return name.end == op.start
    # Init.Tactics.solveByElim accepts a separate optional star.
    if name.value == "solve_by_elim" and op.value == "*":
        return command or _in_tactic(tokens, first - 2)
    return False


def _needs_operand(tokens: list[Token], first: int, *, command: bool = False) -> bool:
    """Is the token just before this scope a prefix or infix operator?"""
    if not first or _postfix(tokens, first, command):
        return False
    previous = tokens[first - 1]
    if previous.value == "exact":
        return _in_tactic(tokens, first - 1)
    if previous.value == "return" and previous.line < tokens[first].line:
        return tokens[first].column > previous.column
    return previous.value in _CONTINUE


def _expression_scope(tokens: list[Token], start: int, command: bool, results: set[int]) -> bool:
    if not command:
        return not _terminal_command(tokens, start, results)
    # A known command wins over a completed value on the same line,
    # including a bare return. An unfinished prefix still needs a value.
    return _needs_operand(tokens, start, command=True) and tokens[start - 1].value != "return"


def command_scopes(tokens: list[Token], start: int, previous: int) -> list[int]:
    """Separate scopes introducing a declaration from the preceding program.

    This is called only after identifying an actual command. Even an
    indented wrapper or one sharing a line with a value belongs to it.
    """
    wrappers = _wrappers(tokens, start, previous)
    if wrappers and tokens[wrappers[-1]].continues_expression:
        return []
    wrappers.reverse()
    return wrappers


def empty_scope(tokens: list[Token]) -> bool:
    """A scoped prefix that consumes the rest of a declaration still needs a value."""
    return tokens[-1].value == "in" and bool(_wrappers(tokens, len(tokens)))


_DECLARATIONS = {"def", "theorem", "example", "instance", "abbrev", "opaque"}
_NEEDS_RESULT = (_CONTINUE - {"do"}) | {"in", ";", "("}
_TERM_HEADS = (
    _WRAPPERS
    | _BINDINGS
    | {"#doc", "if", "bif", "match", "match?", "show", "calc", "by", "nomatch", "suffices"}
)


def _ungrouped(tokens: list[Token]) -> Iterator[int]:
    """Only the outer layout can introduce a command. Visit a group once."""
    depth = 0
    for i, token in enumerate(tokens):
        if not depth:
            yield i
        if token.value in OPEN:
            depth += 1
        elif token.value in CLOSE and depth:
            depth -= 1


def _line_separator(tokens: list[Token], i: int, binding: Token) -> bool:
    token, previous = tokens[i], tokens[i - 1]
    # A low-precedence term such as `open Nat in ...` can start a result
    # even at a deeper indent. Ordinary arguments can continue a call.
    # Share the prefix check with the command scanner so postfix indexing,
    # decl_name% and an optional return can finish an initializer.
    return (
        token.line > previous.line
        and (token.column <= binding.column or token.value in _TERM_HEADS)
        and starts_term(tokens, i)
        and previous.value not in {"by", "in", "with", ";", "|"}
        and not _needs_operand(tokens, i)
    )


def _continuation(
    tokens: list[Token], i: int, pending: list[tuple[int, bool]]
) -> tuple[int, int] | None:
    """Pair a local binding with the first token after its initializer."""
    index, assigned = pending[-1]
    token = tokens[i]
    if not assigned:
        if token.value == ":=":
            pending[-1] = index, True
        elif token.value in {"←", "<-"}:
            pending.pop()
        return None
    if token.value == "in":
        # In a draft, keep the expression after `let x := val in`. An
        # initializer can also use `open ... in`, so do not close it yet.
        return index, i + 1
    if token.value == ";" or _line_separator(tokens, i, tokens[index]):
        pending.pop()
        return index, i + int(token.value == ";")
    return None


def _term_result(tokens: list[Token], index: int, first: int, results: set[int]) -> bool:
    # A sequence of actions can end with a binding. Keep its next action
    # at the same indentation, but let a following command start outside.
    return first < len(tokens) and (
        index in results
        or tokens[index - 1].value in _NEEDS_RESULT
        or tokens[first].column == tokens[index].column
    )


def _block_start(tokens: list[Token], i: int, pending: list[tuple[int, bool]]) -> Token | None:
    if not pending or not pending[-1][1] or tokens[i].value not in {"do", "by"}:
        return None
    if i + 1 < len(tokens) and tokens[i + 1].value != "{":
        return tokens[i + 1]
    return None


def _term_layout(
    tokens: list[Token], pending: list[tuple[int, bool]], terminal: int | None
) -> Iterator[int]:
    """Skip the actions of an unbraced initializer, including internal semicolons."""
    block: Token | None = None
    for i in _ungrouped(tokens):
        token = tokens[i]
        if block:
            # A terminal page cannot be a tactic, even if it is aligned
            # with the last one. Preserve a separator at the block's end.
            if i != terminal and (token.line == block.line or token.column >= block.column):
                continue
            block = None
            if tokens[i - 1].value == ";":
                yield i - 1
        yield i
        if i == terminal:
            return
        block = _block_start(tokens, i, pending)


def _binding_results(tokens: list[Token], terminal: int | None = None) -> set[int]:
    """Index local results once, including nested and consecutive bindings.

    Lean.Parser.Term.optSemicolon accepts a semicolon or a line break.
    The binding can start inline and its result can start at column one.
    In a do or tactic block, a final binding can instead end the sequence.
    """
    results: set[int] = set()
    pending: list[tuple[int, bool]] = []
    for i in _term_layout(tokens, pending, terminal):
        word = tokens[i].value
        if word in _DECLARATIONS or word.startswith("#guard"):
            pending.clear()
        elif pending and (pair := _continuation(tokens, i, pending)):
            index, first = pair
            if _term_result(tokens, index, first, results):
                results.add(first)
        if word in _BINDINGS and i and tokens[i - 1].value not in {"if", "unless"}:
            pending.append((i, False))
    return results


def operand_start(tokens: list[Token], first: int) -> bool:
    """Can a grouped term here stand on its own before an infix operator?"""
    if not first or tokens[first - 1].value in {"(", "[", "⟨", ",", ";", "in"}:
        return True
    if _needs_operand(tokens, first):
        return True
    # A line break can resume a local binding or continue an application.
    # Share the command reader's layout decisions on a bounded prefix.
    if tokens[first - 1].line == tokens[first].line:
        return False
    begin = max(0, first - 256)
    return first - begin in _binding_results(tokens[begin : first + 1])


def _terminal_command(tokens: list[Token], first: int, results: set[int] | None = None) -> bool:
    """Can the outermost wrapper begin a new command here?"""
    if not first:
        return True
    previous = tokens[first - 1]
    if previous.value != "in" and (
        previous.line == tokens[first].line or _needs_operand(tokens, first)
    ):
        return False
    # Only one terminal document can consume the end of a file. For
    # recurring scopes the caller supplies the shared index.
    return first not in (results if results is not None else _binding_results(tokens, first))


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
