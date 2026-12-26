"""Lean-aware source tokenization without loading imports or executing syntax extensions."""

from __future__ import annotations

import re
from collections.abc import Collection
from dataclasses import replace
from functools import cached_property

from .documents import Documents, mark_unfinished_genres
from .headers import header_parts
from .identifiers import canonical, identifier_continue, identifier_start
from .model import CLOSE as CLOSE
from .model import DOCUMENT, Lexed, Source, Token
from .model import OPEN as OPEN

RAW = re.compile(r'r(#+)?"')
SPACE = re.compile(r"\s+")
INDEX = re.compile(r"[0-9][0-9_]*")
NUMBER = re.compile(
    r"(?:0[xX][a-fA-F0-9_]+|0[bB][01_]+|0[oO][0-7_]+|"
    r"[0-9][0-9_]*(?:\.(?!\.)[0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?)"
)
# Fixed Init keywords have no whitespace requirement. The extra
# #guard_msg_kind command from Lean's tests also has a required "in".
GUARD_DIRECTIVES = ("#guard_msgs", "#guard_expr", "#guard_panic")
# Lean's command parser can start immediately after a numeral. These
# directive prefixes continue to win over the single BitVec token '#'.
HASH_DIRECTIVES = (
    "#check",
    "#discr_tree_",
    "#dump_async_env_state",
    "#eval",
    "#exit",
    "#grind_lint",
    "#guard",
    "#html",
    "#import_path",
    "#info_trees",
    "#print",
    "#reduce",
    "#show_deprecated_modules",
    "#synth",
    "#time",
    "#version",
    "#where",
    "#with_exporting",
)
MESSAGE_KIND = re.compile(r"#guard_msg_kind\s+[^\s()]+\s+in\b")
BOOL_LITERALS = frozenset({"true", "false", "Bool.true", "Bool.false"})
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
# Match Init's bitwise operators before their shorter prefixes. In
# particular the last bar of '|||' is never a match arm or a let fallback.
OPERATORS = re.compile(
    r"Σ'|"
    # Init.Data.List.Basic uses colons inside all three list relations.
    r"<:\+:|<:\+|<\+:|"
    r"\|\|\||&&&|\^\^\^|<<<|>>>|::=|:=|::|=>|->|<-|==|!=|<=|>=|&&|\|\||<;>|\.\.|\|>|<\||\+\+|==>|--"
)
# Lean permits braces within names. Only a leading '{' starts an attribute splice.
HTML_FIELD = re.compile(r"\s*(?:[\w!?']+|«[^»]+»)\s*(?::=|with\b)")
HTML_TAG = re.compile(r"</?[a-zA-Z][^ \t\n\f\r\x00/>]*")
HTML_ATTRIBUTE = re.compile(r"""[^\s"'/>=]+""")
COMMENT_MARK = re.compile(r"/-|-/")


class Lexer:
    def __init__(self, source: Source, guards: Collection[int] = ()):
        self.guards = guards
        self.source = source
        self.s = source.text
        self.out = Lexed()
        self.documents = Documents(source)
        self.groups: list[int] = []

    def emit(self, i: int, end: int, kind: str = "symbol") -> int:
        if end > i:
            if len(self.out.tokens) >= 350000:
                raise ValueError("Source exceeds 350,000 tokens. Split the file.")
            token = self.source.token(i, end, kind)
            # A segment of an interpolated literal can itself equal a keyword or bracket.
            if kind == "literal":
                token = Token("literal:" + token.value, i, end, token.line, token.column, kind)
            elif self.out.docs:
                # A field's doc comment is part of its modifiers. Keep its layout
                # column without changing the identifier's diagnostic location.
                doc = self.out.docs[-1][0]
                if not self.out.tokens or self.out.tokens[-1].end <= doc:
                    token = replace(token, doc_column=self.source.at(doc)[1])
            if token.value in OPEN:
                self.groups.append(len(self.out.tokens))
            elif token.value in CLOSE and self.groups:
                self.groups.pop()
            self.out.tokens.append(token)
        return end

    def block(self, i: int) -> int:
        depth = 1
        for match in COMMENT_MARK.finditer(self.s, i + 2):
            depth += 1 if match[0] == "/-" else -1
            if depth == 0:
                end = match.end()
                if self.s.startswith("/--", i) and not self.s.startswith("/---", i):
                    self.out.docs.append((i, end))
                self.out.comments.append((i, end))
                return end
        self.out.errors.append((i, "Unclosed block comment"))
        self.out.comments.append((i, len(self.s)))
        return len(self.s)

    def raw_end(self, m: re.Match[str]) -> int:
        close = '"' + (m[1] or "")
        end = self.s.find(close, m.end())
        if end == -1:
            self.out.errors.append((m.start(), "Unclosed raw string"))
            return self.documents.title_end(self.out.tokens, m.start())
        return end + len(close)

    def string(self, i: int, depth: int) -> int:
        # Lean interpolators (s!, m!, f!, ...) leave executable terms inside braces.
        interpolation = i > 0 and self.s[i - 1] == "!"
        start = i
        i += 1
        while i < len(self.s):
            c = self.s[i]
            if c == '"':
                return self.emit(start, i + 1, "literal")
            if c == "\\" or (interpolation and self.s.startswith("{{", i)):
                i += 2
            elif c == "{" and interpolation:
                self.emit(start, i, "literal")
                self.emit(i, i + 1)
                i = self.scan(i + 1, depth + 1)
                start = i
            else:
                i += 1
        self.out.errors.append((start, "Unclosed string"))
        end = self.documents.title_end(self.out.tokens, start)
        return self.emit(start, end, "literal")

    def hash_token(self, i: int) -> int:
        # Init's BitVec notation has no whitespace around the hash.
        # In 0#width, width is an expression, not a directive named #width.
        if self.out.tokens and self.out.tokens[-1].end == i:
            if self.s.startswith("#'", i):
                return self.emit(i, i + 2)
            if self.out.tokens[-1].kind == "number" and not self.s.startswith(HASH_DIRECTIVES, i):
                return self.emit(i, i + 1)
        if not self.s.startswith("#guard", i):
            return self.ident(i)
        if i in self.guards:
            return self.emit(i, i + 6, "command")
        for directive in GUARD_DIRECTIVES:
            if self.s.startswith(directive, i):
                return self.emit(i, i + len(directive), "ident")
        if MESSAGE_KIND.match(self.s, i):
            return self.emit(i, i + len("#guard_msg_kind"), "ident")
        return self.emit(i, i + 6, "ident")

    def ident(self, i: int) -> int:
        # Each dotted component is either one «escape» or one bare word.
        # The next word may be a command immediately after the closing ».
        j = i + int(self.s[i] == "#")
        while j < len(self.s) and identifier_start(self.s[j]):
            if self.s[j] == "«":
                end = self.s.find("»", j + 1)
                if end == -1:
                    self.out.errors.append((j, "Unclosed quoted identifier"))
                    return self.emit(i, len(self.s), "broken")
                j = end + 1
            else:
                j += 1
                while j < len(self.s) and identifier_continue(self.s[j]):
                    j += 1
            if j + 1 >= len(self.s) or self.s[j] != "." or not identifier_start(self.s[j + 1]):
                break
            j += 1
        return self.emit(i, j, "ident")

    @cached_property
    def markup_imports(self) -> set[str]:
        # By the first markup expression the header is already complete.
        known = {"Lean.Data.Html": "html", "ProofWidgets": "jsx"}
        result = set()
        for part in header_parts(self.out.tokens):
            if part.name:
                name = canonical(part.name.value)
                for root, language in known.items():
                    if name == root or name.startswith(root + "."):
                        result.add(language)
        return result

    def number(self, i: int) -> int:
        # In row.1.buckets and row.1.2, the next dot starts a projection.
        # The same dot in 1. or 1.2 is part of a decimal literal.
        tokens = self.out.tokens
        projection = bool(tokens) and tokens[-1].value == "." and tokens[-1].end == i
        match = (INDEX if projection else NUMBER).match(self.s, i)
        if match is None:
            raise ValueError("Expected a numeric token")
        return self.emit(i, match.end(), "number")

    def token(self, i: int, depth: int) -> int:
        c = self.s[i]
        if c == '"':
            return self.string(i, depth)
        if c == "r" and (m := RAW.match(self.s, i)):
            return self.emit(i, self.raw_end(m), "literal")
        if c == "'" and (m := CHAR.match(self.s, i)):
            return self.emit(i, m.end(), "literal")
        if "0" <= c <= "9":
            return self.number(i)
        if c == "#":
            return self.hash_token(i)
        if identifier_start(c):
            return self.ident(i)
        return self.symbol(i, depth)

    def symbol(self, i: int, depth: int) -> int:
        if self.s.startswith(("=>", ":::"), i) and (
            region := self.documents.consume(self.out.tokens, i, bool(depth or self.groups))
        ):
            end, stop = region
            self.emit(i, end)
            self.out.tokens[-1] = replace(
                self.out.tokens[-1], value=DOCUMENT, kind="literal", omits_document=True
            )
            self.out.documents.append((end, stop))
            return stop
        match = OPERATORS.match(self.s, i)
        return self.emit(i, match.end() if match else i + 1)

    def _html_start(self, i: int) -> bool:
        tokens = self.out.tokens
        if len(tokens) < 2:
            return False
        name, sign = tokens[-2:]
        if name.value not in {"html", "jsx"} or sign.value != "%" or name.end != sign.start:
            return False
        # In the absence of the HTML grammar, html%{field := value} can
        # instead be the remainder of a local value modulo a record.
        if name.value in self.markup_imports or not HTML_FIELD.match(self.s, i + 1):
            return True
        return not self._record_modulo(name.value)

    def _record_modulo(self, name: str) -> bool:
        for token in reversed(self.out.tokens[-98:-2]):
            if token.value in {"def", "example", "instance", "Html", "Lean.Html"}:
                break
            if token.value == name:
                return True
        return False

    def _tag_piece(self, i: int) -> int:
        # Whitespace inside a tag can include Lean comments. Quoted attributes
        # consume string escapes, even if their text contains braces or '>'.
        if self.s.startswith("--", i):
            end = self.s.find("\n", i + 2)
            return end if end >= 0 else len(self.s)
        if self.s.startswith("/-", i):
            return self.block(i)
        if raw := RAW.match(self.s, i):
            return self.raw_end(raw)
        if self.s[i] == '"':
            j = i + 1
            while j < len(self.s):
                if self.s[j] == '"':
                    return j + 1
                j += 2 if self.s[j] == "\\" else 1
            return len(self.s)
        match = HTML_ATTRIBUTE.match(self.s, i)
        return match.end() if match else i + 1

    def _tag_kind(self, introducer: Token, i: int) -> str:
        if introducer.value == "jsx" and self.s[i + 1].isupper():
            return "component"
        return "element"

    def html(self, i: int, depth: int) -> int:
        """Keep html% and jsx% text as literal segments. Recursively scan only Lean splices."""
        self.out.tokens.pop()
        introducer = self.out.tokens.pop()
        begin = start = introducer.start
        tag = ""
        i += 1
        while i < len(self.s):
            c = self.s[i]
            if c == "}" and not tag:
                return self.emit(start, i + 1, "literal")
            if c == "{":
                self.emit(start, i, "literal")
                # A component field can expect proof evidence. Only assume data
                # for ordinary HTML attributes and interpolated content.
                self.emit(i, i + 1, "symbol" if tag == "component" else "html_splice")
                i = self.scan(i + 1, depth + 1)
                start = i
            elif c == ">":
                tag = ""
                i += 1
            elif tag:
                i = self._tag_piece(i)
            elif self.s.startswith("<!--", i):
                end = self.s.find("-->", i + 4)
                if end < 0:
                    break
                i = end + 3
            elif c == "<" and (match := HTML_TAG.match(self.s, i)):
                tag = self._tag_kind(introducer, i)
                i = match.end()
            else:
                i += 1
        self.out.errors.append((begin, "Unclosed HTML literal"))
        return self.emit(start, len(self.s), "literal")

    def _trivia(self, i: int) -> int:
        if m := SPACE.match(self.s, i):
            return m.end()
        if self.s.startswith("--", i):
            end = self.s.find("\n", i)
            end = len(self.s) if end == -1 else end
            self.out.comments.append((i, end))
            return end
        if self.s.startswith("/-", i):
            return self.block(i)
        return i

    def scan(self, i: int = 0, depth: int = 0, *, header: bool = False) -> int:
        if depth > 64:
            raise ValueError("Interpolation nesting exceeds 64 levels")
        braces = 0
        while i < len(self.s):
            if (next_pos := self._trivia(i)) != i:
                i = next_pos
            elif header and not identifier_start(self.s[i]):
                # A valid header contains only identifiers and trivia. Parsing
                # the words into directives is shared with full-file scans.
                return i
            elif self.s[i] == "{" and self._html_start(i):
                i = self.html(i, depth)
            elif depth and self.s[i] == "}" and not braces:
                return self.emit(i, i + 1)
            else:
                braces += int(self.s[i] == "{") - int(self.s[i] == "}")
                i = self.token(i, depth)
        return i


def _quotation_boundary(tokens: list[Token], i: int) -> bool:
    """Do not pair stray punctuation with a delimiter in a later alternative."""
    if tokens[i].value != ")" or i + 1 == len(tokens):
        return False
    following = tokens[i + 1]
    return following.line > tokens[i].line or following.value in {"=>", "|", ";"}


def _groups(tokens: list[Token], start: int) -> dict[int, int]:
    """Pair other delimiters independently. An unmatched token can be user syntax."""
    stacks: dict[str, list[int]] = {k: [] for k in OPEN if k != "("}
    pairs = {}
    for i in range(start, len(tokens)):
        value = tokens[i].value
        if _quotation_boundary(tokens, i):
            for stack in stacks.values():
                stack.clear()
        elif value in stacks:
            stacks[value].append(i)
        elif (opening := CLOSE.get(value)) in stacks and stacks[opening]:
            pairs[stacks[opening].pop()] = i
    return pairs


def _captured_paren(tokens: list[Token], i: int) -> bool:
    """A parenthesis captured with %$ is a parser token and can appear alone."""
    return (
        i + 2 < len(tokens)
        and tokens[i + 1].value == "%"
        and tokens[i + 2].value == "$"
        and tokens[i].end == tokens[i + 1].start
        and tokens[i + 1].end == tokens[i + 2].start
    )


def _quotation_end(tokens: list[Token], start: int, pairs: dict[int, int]) -> int | None:
    """Parentheses inside complete non-parenthesis groups cannot close a quotation."""
    depth = 0
    i = start
    while i < len(tokens):
        value = tokens[i].value
        if i != start and value in {"(", ")"} and _captured_paren(tokens, i):
            i += 1
            continue
        if value == "(":
            depth += 1
        elif value == ")":
            depth -= 1
            if not depth:
                return i
        i = pairs.get(i, i) + 1
    return None


def _templates(tokens: list[Token]) -> list[Token]:
    """Keep quoted syntax as data. It is not an executed placeholder or an actual proof."""
    result = []
    pairs = None
    i = 0
    while i < len(tokens):
        first = tokens[i]
        if first.value != "`" or i + 1 == len(tokens) or tokens[i + 1].value != "(":
            result.append(first)
            i += 1
            continue
        if pairs is None:
            pairs = _groups(tokens, i + 1)
        end = _quotation_end(tokens, i + 1, pairs)
        if end is None:
            result.extend(tokens[i:])
            break
        quoted = tokens[i + 1 : end + 1]
        value = "template:" + " ".join(k.value for k in quoted)
        # A quoted page is data too. Preserve the omission through folding
        # without relying on a sentinel string that user data could contain.
        result.append(
            Token(
                value,
                first.start,
                tokens[end].end,
                first.line,
                first.column,
                "literal",
                omits_document=any(t.omits_document for t in quoted),
            )
        )
        i = end + 1
    return result


def lex(source: Source, guards: Collection[int] = ()) -> Lexed:
    lexer = Lexer(source, guards)
    lexer.scan()
    mark_unfinished_genres(lexer.out.tokens, lexer.groups)
    lexer.out.tokens = _templates(lexer.out.tokens)
    return lexer.out
