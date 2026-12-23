"""Lean-aware source tokenization without loading imports or executing syntax extensions."""

from __future__ import annotations

import re
import unicodedata

from .model import Lexed, Source, Token

OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄", "⟪": "⟫"}
CLOSE = {v: k for k, v in OPEN.items()}
RAW = re.compile(r'r(#+)?"')
SPACE = re.compile(r"\s+")
NUMBER = re.compile(
    r"(?:0[xX][a-fA-F0-9_]+|0[bB][01_]+|0[oO][0-7_]+|"
    r"[0-9][0-9_]*(?:\.(?!\.)[0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?)"
)
BOOL_LITERALS = frozenset({"true", "false", "Bool.true", "Bool.false"})
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
OPERATORS = re.compile(r"::=|:=|::|=>|->|<-|==|!=|<=|>=|&&|\|\||<;>|\.\.|\|>|<\||\+\+|==>|--")
# Lean permits braces within names. Only a leading '{' starts an attribute splice.
HTML_TAG = re.compile(r"</?[a-zA-Z][^ \t\n\f\r\x00/>]*")
HTML_ATTRIBUTE = re.compile(r"""[^\s"'/>=]+""")
COMMENT_MARK = re.compile(r"/-|-/")


def identifier_start(c: str) -> bool:
    return c.isalpha() or c in "_«" or "𝔸" <= c <= "𝟿"


def identifier_continue(c: str) -> bool:
    return c.isalnum() or c in "_'!?" or unicodedata.category(c) in {"Mn", "Mc", "Lm"}


class Lexer:
    def __init__(self, source: Source):
        self.source = source
        self.s = source.text
        self.out = Lexed()

    def emit(self, i: int, end: int, kind: str = "symbol") -> int:
        if end > i:
            if len(self.out.tokens) >= 350000:
                raise ValueError("Source exceeds 350,000 tokens. Split the file.")
            token = self.source.token(i, end, kind)
            # A segment of an interpolated literal can itself equal a keyword or bracket.
            if kind == "literal":
                token = Token("literal:" + token.value, i, end, token.line, token.column, kind)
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

    def raw(self, m: re.Match[str]) -> int:
        close = '"' + (m[1] or "")
        end = self.s.find(close, m.end())
        if end == -1:
            self.out.errors.append((m.start(), "Unclosed raw string"))
            return self.emit(m.start(), len(self.s), "literal")
        return self.emit(m.start(), end + len(close), "literal")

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
        return self.emit(start, len(self.s), "literal")

    def ident(self, i: int) -> int:
        j = i + int(self.s[i] == "#")
        while j < len(self.s):
            if self.s[j] == "«":
                end = self.s.find("»", j + 1)
                if end == -1:
                    self.out.errors.append((j, "Unclosed quoted identifier"))
                    return self.emit(i, len(self.s), "ident")
                j = end + 1
            elif (
                identifier_continue(self.s[j])
                or identifier_start(self.s[j])
                or self.s[j] == "."
                and j + 1 < len(self.s)
                and identifier_start(self.s[j + 1])
            ):
                j += 1
            else:
                break
        return self.emit(i, j, "ident")

    def token(self, i: int, depth: int) -> int:
        c = self.s[i]
        if c == '"':
            return self.string(i, depth)
        if c == "r" and (m := RAW.match(self.s, i)):
            return self.raw(m)
        if c == "'" and (m := CHAR.match(self.s, i)):
            return self.emit(i, m.end(), "literal")
        if "0" <= c <= "9" and (m := NUMBER.match(self.s, i)):
            return self.emit(i, m.end(), "number")
        if identifier_start(c) or c == "#":
            return self.ident(i)
        match = OPERATORS.match(self.s, i)
        return self.emit(i, match.end() if match else i + 1)

    def _html_start(self) -> bool:
        tokens = self.out.tokens
        if len(tokens) < 2:
            return False
        name, sign = tokens[-2:]
        return name.value == "html" and sign.value == "%" and name.end == sign.start

    def _tag_piece(self, i: int) -> int:
        # Whitespace inside a tag can include Lean comments. Quoted attributes
        # consume string escapes, even if their text contains braces or '>'.
        if self.s.startswith("--", i):
            end = self.s.find("\n", i + 2)
            return end if end >= 0 else len(self.s)
        if self.s.startswith("/-", i):
            return self.block(i)
        if self.s[i] == '"':
            j = i + 1
            while j < len(self.s):
                if self.s[j] == '"':
                    return j + 1
                j += 2 if self.s[j] == "\\" else 1
            return len(self.s)
        match = HTML_ATTRIBUTE.match(self.s, i)
        return match.end() if match else i + 1

    def html(self, i: int, depth: int) -> int:
        """Keep html% text as literal segments. Recursively scan only Lean splices."""
        self.out.tokens.pop()
        begin = start = self.out.tokens.pop().start
        tag = False
        i += 1
        while i < len(self.s):
            c = self.s[i]
            if c == "}":
                return self.emit(start, i + 1, "literal")
            if c == "{":
                self.emit(start, i, "literal")
                self.emit(i, i + 1)
                i = self.scan(i + 1, depth + 1)
                start = i
            elif c == ">":
                tag = False
                i += 1
            elif tag:
                i = self._tag_piece(i)
            elif self.s.startswith("<!--", i):
                end = self.s.find("-->", i + 4)
                if end < 0:
                    break
                i = end + 3
            elif c == "<" and (match := HTML_TAG.match(self.s, i)):
                tag = True
                i = match.end()
            else:
                i += 1
        self.out.errors.append((begin, "Unclosed HTML literal"))
        return self.emit(start, len(self.s), "literal")

    def scan(self, i: int = 0, depth: int = 0) -> int:
        if depth > 64:
            raise ValueError("Interpolation nesting exceeds 64 levels")
        braces = 0
        while i < len(self.s):
            if m := SPACE.match(self.s, i):
                i = m.end()
            elif self.s.startswith("--", i):
                end = self.s.find("\n", i)
                end = len(self.s) if end == -1 else end
                self.out.comments.append((i, end))
                i = end
            elif self.s.startswith("/-", i):
                i = self.block(i)
            elif self.s[i] == "{" and self._html_start():
                i = self.html(i, depth)
            elif depth and self.s[i] == "}" and not braces:
                return self.emit(i, i + 1)
            else:
                braces += int(self.s[i] == "{") - int(self.s[i] == "}")
                i = self.token(i, depth)
        return i


def _quotation_end(tokens: list[Token], start: int) -> int | None:
    """A custom braced production may use a parenthesis as a literal token."""
    depth = 0
    groups = []
    for i in range(start, len(tokens)):
        value = tokens[i].value
        if value == "(":
            depth += 1
        elif value == ")":
            if groups and depth == groups[-1]:
                continue
            depth -= 1
            if not depth:
                return i
        elif value in OPEN:
            groups.append(depth)
        elif value in CLOSE and groups:
            depth = groups.pop()
    return None


def _templates(tokens: list[Token]) -> list[Token]:
    """Keep quoted syntax as data. It is not an executed placeholder or an actual proof."""
    result = []
    i = 0
    while i < len(tokens):
        first = tokens[i]
        if first.value != "`" or i + 1 == len(tokens) or tokens[i + 1].value != "(":
            result.append(first)
            i += 1
            continue
        end = _quotation_end(tokens, i + 1)
        if end is None:
            result.extend(tokens[i:])
            break
        value = "template:" + " ".join(k.value for k in tokens[i + 1 : end + 1])
        result.append(
            Token(value, first.start, tokens[end].end, first.line, first.column, "literal")
        )
        i = end + 1
    return result


def lex(source: Source) -> Lexed:
    lexer = Lexer(source)
    lexer.scan()
    lexer.out.tokens = _templates(lexer.out.tokens)
    return lexer.out
