"""Recover command boundaries, modifiers and signatures without applying user syntax."""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from collections.abc import Iterator
from dataclasses import dataclass, field

from .declaration_header import LOCAL_BINDINGS as LOCAL_BINDINGS
from .declaration_header import has_signature, unification_hint
from .declaration_header import outer_indices as outer_indices
from .declaration_header import signature_tokens as signature_tokens
from .headers import header_parts
from .identifiers import canonical, components, declaration_slot, declaration_token
from .lexer import CLOSE, GUARD_DIRECTIVES, OPEN
from .model import Lexed, Token
from .scoped import command_scopes, mark_expression_scopes

# The fun parser accepts both spellings. Keep the source token unchanged
# for excerpts, offsets and comparison fingerprints. Match arms use =>.
FUN_ARROWS = frozenset({"=>", "↦"})
PROOF_KINDS = {"theorem", "lemma", "corollary", "proposition", "fact"}
VALUES = {"def", "abbrev", "opaque", "instance", "example", "axiom", "constant"}
LET_VARIANTS = {"let_fun", "let_λ", "let_delayed", "let_tmp"}
EXISTENTIALS = frozenset({"∃", "exists"})
QUANTIFIERS = EXISTENTIALS | {"∀", "forall"}
BINDER_PREFIXES = LOCAL_BINDINGS | LET_VARIANTS | QUANTIFIERS | {"rec", "mut", "fun", "λ"}
TYPES = {"structure", "class", "inductive", "coinductive"}
META = {"macro", "macro_rules", "elab", "elab_rules", "syntax"} | {
    "unif_hint",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "postfix",
    "prefix",
}
EVAL = {"#eval", "#eval!", "#html"}
ACTIONS = EVAL | {"initialize", "builtin_initialize", "run_cmd", "run_meta"}
NAMED = VALUES | TYPES | PROOF_KINDS | {"unif_hint"}
PROGRAM_KINDS = VALUES | TYPES | META | ACTIONS
NAMED_PROGRAMS = (NAMED & PROGRAM_KINDS) - {"example"}
CHECKS = {"#guard", "#guard_msg_kind", *GUARD_DIRECTIVES}
SAME_LINE = CHECKS | EVAL | {"def", "theorem", "lemma", "abbrev", "example", "opaque"}
# The result of #guard can be followed by another command on the same
# line. Do not promote legal names such as 'constant' or 'fact' to keywords.
AFTER_CHECK = PROGRAM_KINDS | SAME_LINE
# These command names are available as identifiers with Init's grammar.
ORDINARY = (PROOF_KINDS - {"theorem"}) | {
    "constant",
    "module",
    "prelude",
    "register_option",
    "register_builtin_option",
    "syntax_cat",
    "universes",
    "variable?",
    "initialize_simps_projections",
    "unif_hint",
}
DIRECTIVES = {
    *CHECKS,
    "end",
    "namespace",
    "section",
    "module",
    "prelude",
    "import",
    "deprecated_module",
    "grind_annotated",
    "open",
    "export",
    "set_option",
    "variable",
    "variable?",
    "universe",
    "universes",
    "attribute",
    "mutual",
    "include",
    "omit",
    "deriving",
    "register_option",
    "register_builtin_option",
    "declare_syntax_cat",
    "syntax_cat",
    "initialize_simps_projections",
    "simproc",
}
COMMANDS = PROGRAM_KINDS | PROOF_KINDS | DIRECTIVES
MODIFIERS = {
    "private",
    "public",
    "meta",
    "noncomputable",
    "unsafe",
    "partial",
    "nonrec",
    "protected",
    "scoped",
    "local",
    "opaque?",
    "nonmeta",
}


@dataclass
class Command:
    tokens: list[Token]
    head: int
    documented: bool
    imported: Token | None = None

    @property
    def kind(self) -> str:
        return self.tokens[self.head].value

    @property
    def keyword(self) -> Token:
        return self.tokens[self.head]

    @property
    def modifiers(self) -> set[str]:
        return {t.value for t in self.tokens[: self.head]}

    @property
    def rest(self) -> list[Token]:
        return self.tokens[self.head + 1 :]

    @property
    def imports_all(self) -> bool:
        return self.imported is not None and self.tokens[self.head + 1].value == "all"

    def name_token(self) -> Token | None:
        if self.kind not in NAMED or self.kind == "example":
            return None
        return declaration_token(self.tokens, self.head)

    @property
    def parameters_start(self) -> int:
        """An instance can have a priority before its optional name."""
        return declaration_slot(self.tokens, self.head) + int(self.name_token() is not None)

    def local_name(self) -> str:
        return t.value if (t := self.name_token()) else ""

    def header(self, typ: list[Token], body: int) -> list[Token]:
        """Parameters before the result type. Exclude groups belonging to that type."""
        stop = bisect_left(self.tokens, typ[0].start, key=lambda t: t.start) - 1 if typ else body
        return self.tokens[:stop]

    def signature(self) -> tuple[list[Token], int]:
        """Return explicit result type (if any) and first value index."""
        colon = None
        bar = None
        marker = len(self.tokens)
        body = marker
        for index, value in signature_tokens(self.tokens, self.head + 1):
            if value == ":" and colon is None:
                colon = index
            elif value == "|" and bar is None:
                # A bar may introduce a constructor, equation or infix
                # relation. Only an equation needs a pattern arrow.
                if self.kind in TYPES or colon is None:
                    marker = body = index
                    break
                bar = index
            elif value == "=>" and bar is not None:
                marker = body = bar
                break
            elif value in {":=", "where"}:
                marker, body = index, index + 1
                break
        return (self.tokens[colon + 1 : marker] if colon is not None else []), body


def _prefix(tokens: list[Token], i: int, pairs: dict[int, int], draft: bool) -> int:
    while i:
        if tokens[i - 1].value in MODIFIERS:
            # A previous value like .local is part of that expression.
            if not draft and i > 1 and tokens[i - 2].value in {".", "`", "|"}:
                break
            i -= 1
        elif (p := pairs.get(i - 1, 0)) and tokens[p - 1].value == "@":
            i = p - 1
        else:
            break
    return i


def _alias_allowed(tokens: list[Token], i: int, start: int) -> bool:
    # These extensions are legal identifiers in ordinary Lean. A reference to
    # a function named fact or lemma must not start a new command.
    if i and tokens[i].value in ORDINARY:
        previous = tokens[i - 1]
        if previous.value in BINDER_PREFIXES or previous.continues_expression:
            return False
    if tokens[i].value in PROOF_KINDS - {"theorem"}:
        if i + 1 == len(tokens) or tokens[i + 1].kind != "ident":
            return False
        if start and tokens[start - 1].value in NAMED | FUN_ARROWS | {":=", "(", "exact"}:
            return False
        if i + 2 >= len(tokens) or tokens[i + 2].value not in {"(", "{", "⦃", "[", ":", ":=", "."}:
            return False
    return True


def _after_operand(tokens: list[Token], i: int, start: int, check: Token) -> bool:
    # An extension such as "lemma" should end a check only with evidence
    # of a fresh declaration. A function application can cross lines.
    # A hint already has a validated binder list, where and turnstile.
    if tokens[i].value not in ORDINARY or tokens[i].value == "unif_hint":
        return True
    # Only an explicit proof extension at command indentation can
    # interrupt a check with a word that is also a legal Lean name.
    if tokens[i].value not in PROOF_KINDS or not start:
        return False
    if tokens[start - 1].value == "in" and command_scopes(tokens, start, -1):
        return has_signature(tokens, i)
    if tokens[start].line <= tokens[start - 1].line or tokens[start].column > check.column:
        return False
    if tokens[start - 1].value == "#guard":
        return False
    return has_signature(tokens, i)


def _after_bar(tokens: list[Token], i: int, start: int) -> bool:
    bar = tokens[start - 1]
    if start < 2 or tokens[start].line == bar.line:
        return False
    if tokens[start - 2].end != bar.start or tokens[start - 2].value == "|":
        return False
    # Directives such as "end" and "open" change the meaning of all
    # subsequent names. They can also be indented inside a namespace.
    # Only ordinary identifiers could still be the next pattern.
    return tokens[i].value not in ORDINARY or _wrapped_command(tokens, i)


def _candidate(tokens: list[Token], i: int, start: int, after_check: Token | None) -> bool:
    if tokens[i].value == "unif_hint" and not unification_hint(tokens, i):
        return False
    if not _alias_allowed(tokens, i, start):
        return False
    if after_check and not _after_operand(tokens, i, start, after_check):
        return False
    if not start:
        return True
    prev = tokens[start - 1]
    if prev.value == "|":
        # A closing bar in |x| can end a definition. A leading bar before
        # a constructor, pattern or quotation cannot end a command.
        return _after_bar(tokens, i, start)
    indented = (
        {"open", "set_option", "module"}
        if after_check
        else {"open", "set_option", "module", "infix"}
    )
    if tokens[start].column > 1 and tokens[i].value in indented:
        return False
    if prev.value in {"`", ".", "class", "deriving", "syntax"}:
        return False
    return _fresh_command(tokens, i, start, bool(after_check))


def _fresh_command(tokens: list[Token], i: int, start: int, after_check: bool) -> bool:
    prev = tokens[start - 1]
    if prev.line < tokens[start].line or prev.value == "in":
        return True
    return tokens[i].value in (AFTER_CHECK if after_check else SAME_LINE)


def _command_token(t: Token, help_line: int) -> bool:
    # #help accepts raw keywords, including "def" and "theorem".
    if t.line == help_line and t.kind != "command":
        return False
    if t.continues_expression or t.kind in {"doc_command", "doc_term"}:
        return t.kind == "doc_command"
    return t.value in COMMANDS or (t.column == 1 and len(t.value) > 1 and t.value.startswith("#"))


def _command_start(
    tokens: list[Token], i: int, stack: list[int], pairs: dict[int, int], after_check: Token | None
) -> int | None:
    t = tokens[i]
    # Fixed command keywords survive parser recovery and indented wrappers.
    # Complete quotations have already been reduced to inert tokens.
    if t.value in CHECKS or t.kind == "doc_command":
        return i
    draft = bool(stack and tokens[stack[0]].kind == "unfinished_genre")
    start = _prefix(tokens, i, pairs, draft)
    if stack:
        if draft:
            return start if tokens[start].layout_column == 1 and t.value not in ORDINARY else None
        if t.column != 1 or t.value not in NAMED or tokens[stack[0]].value == "(":
            return None
    return start if _candidate(tokens, i, start, after_check) else None


def _boundaries(tokens: list[Token], guards: dict[int, int]) -> Iterator[tuple[int, int]]:
    stack: list[int] = []
    pairs: dict[int, int] = {}
    help_line = 0
    after_check = None
    check_end = 0
    for i, t in enumerate(tokens):
        # Trust the complete command range. A legal operand name or a
        # delimiter in a recovered check cannot open another declaration.
        if t.start < check_end:
            continue
        v = t.value
        if v in OPEN:
            stack.append(i)
        elif v in CLOSE and stack:
            pairs[i] = stack.pop()
        elif _command_token(t, help_line):
            if v == "#help" and not stack:
                help_line = t.line
            start = _command_start(tokens, i, stack, pairs, after_check)
            if start is not None:
                stack.clear()
                check_end = guards.get(t.start, 0)
                after_check = t if v == "#guard" else None
                yield start, i


def _wrapped_command(tokens: list[Token], i: int) -> bool:
    t = tokens[i]
    if t.value == "unif_hint":
        return unification_hint(tokens, i)
    if t.value in ORDINARY:
        return t.value in PROOF_KINDS | {"constant"} and has_signature(tokens, i)
    if t.value == "@":
        return i + 1 < len(tokens) and tokens[i + 1].value == "["
    return _command_token(t, 0) or t.value in MODIFIERS or t.kind == "command"


def _command_ranges(tokens: list[Token], guards: dict[int, int]) -> list[tuple[int, int]]:
    mark_expression_scopes(tokens, _wrapped_command)
    bounds = []
    previous = -1
    for start, head in _boundaries(tokens, guards):
        for i in command_scopes(tokens, start, previous):
            bounds.append((i, i))
        bounds.append((start, head))
        previous = head
    if tokens and (not bounds or bounds[0][0]):
        bounds.insert(0, (0, 0))
    return bounds


def commands(lexed: Lexed, guards: dict[int, int] | None = None) -> Iterator[Command]:
    tokens = lexed.tokens
    body = 0
    for part in header_parts(tokens):
        yield Command(tokens[part.start : part.end], part.head - part.start, False, part.name)
        body = part.end
    # Reset command boundaries at the first body token, even on the same line.
    bounds = [(body + i, body + head) for i, head in _command_ranges(tokens[body:], guards or {})]
    for j, (start, head) in enumerate(bounds):
        end = bounds[j + 1][0] if j + 1 < len(bounds) else len(tokens)
        if head >= end:
            continue
        offset = tokens[start].start
        doc = bisect_right(lexed.docs, offset, key=lambda span: span[1]) - 1
        documented = doc >= 0 and (start == 0 or lexed.docs[doc][0] >= tokens[start - 1].end)
        yield Command(
            tokens[start:end],
            head - start,
            documented or any(t.value == "inherit_doc" for t in tokens[start:head]),
        )


@dataclass
class Scope:
    namespace: str = ""
    public: bool = True
    module: bool = False
    expose: bool = False
    mutual: int | None = None
    stack: list[tuple[str, bool, bool, int | None]] = field(default_factory=list)

    def update(self, cmd: Command) -> None:
        if cmd.kind == "module":
            self.module = True
            self.public = False
        elif cmd.kind in {"namespace", "section", "mutual"}:
            self._open(cmd)
            if cmd.kind == "mutual":
                self.mutual = cmd.keyword.start
            self.public |= "public" in cmd.modifiers
            self.expose |= "expose" in cmd.modifiers
        elif cmd.kind == "end" and self.stack:
            self._close(cmd)

    def _open(self, cmd: Command) -> None:
        name = cmd.rest[0].value if cmd.kind == "namespace" and cmd.rest else ""
        if len(self.namespace) + len(name) >= 1024:
            raise ValueError("Namespace exceeds 1,024 characters")
        for part in components(name) if name else ("",):
            if len(self.stack) >= 256:
                raise ValueError("Scope nesting exceeds 256 levels")
            self.stack.append((self.namespace, self.public, self.expose, self.mutual))
            if part:
                self.namespace += part + "."

    def _close(self, cmd: Command) -> None:
        # Both "namespace A.B / end B" and "namespace A / namespace B /
        # end A.B" are valid. A quoted component can itself contain dots.
        target = cmd.rest[0].value if cmd.rest else ""
        count = 1
        if target and self.stack[-1][0] != self.namespace:
            prefix = "." + canonical(self.namespace)
            if prefix.endswith("." + canonical(target) + "."):
                count = sum(1 for _ in components(target))
        for _ in range(min(count, len(self.stack))):
            self.namespace, self.public, self.expose, self.mutual = self.stack.pop()

    def name(self, cmd: Command) -> str:
        name = cmd.local_name()
        if not name:
            return f"<{cmd.kind}>"
        if len(name) + len(self.namespace) > 2048:
            raise ValueError("Qualified identifier exceeds 2,048 characters")
        if canonical(name).startswith("_root_."):
            return name.partition(".")[2]
        return self.namespace + name

    def exposed(self, cmd: Command) -> bool:
        if not cmd.local_name() or {"private", "local"} & cmd.modifiers:
            return False
        return self.public or "public" in cmd.modifiers or cmd.kind == "unif_hint"

    def exported_signature(self, cmd: Command) -> bool:
        if not self.module or cmd.kind not in NAMED:
            return False
        if cmd.modifiers & {"private", "local"}:
            return False
        return (
            cmd.kind == "unif_hint"
            or "public" in cmd.modifiers
            or (self.public and cmd.kind != "example")
        )

    def exported_body(self, cmd: Command) -> bool:
        if "no_expose" in cmd.modifiers:
            return False
        if cmd.kind in TYPES or cmd.kind in {"abbrev", "instance", "unif_hint"}:
            return True
        return "expose" in cmd.modifiers or (self.expose and cmd.kind == "def")
