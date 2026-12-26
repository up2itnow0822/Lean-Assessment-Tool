"""Shared representation. Internal offsets are scalar indices, spans are half open."""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass, field, replace
from functools import cached_property

Span = tuple[int, int]
OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄", "⟪": "⟫"}
CLOSE = {v: k for k, v in OPEN.items()}
# A synthetic token representing a document opener. Its content is never
# used as executable syntax, a user-authored literal, or proof evidence.
DOCUMENT = "verso:document"


@dataclass(frozen=True, slots=True)
class Token:
    value: str
    start: int
    end: int
    line: int
    column: int
    kind: str = "symbol"
    doc_column: int = 0
    omits_document: bool = False
    continues_expression: bool = False
    operator_part: bool = False

    def index_bang(self, previous: str) -> bool:
        """Distinguish the partial indexing suffix xs[i]! from boolean negation."""
        return self.value == "!" and previous == "]"

    @property
    def layout_column(self) -> int:
        return self.doc_column or self.column


@dataclass(frozen=True)
class Source:
    path: str
    text: str

    def __post_init__(self):
        text = self.text.removeprefix("\ufeff").replace("\r\n", "\n")
        object.__setattr__(self, "text", text)

    @cached_property
    def starts(self) -> tuple[int, ...]:
        return (0, *(i + 1 for i, c in enumerate(self.text) if c == "\n"))

    def at(self, offset: int) -> tuple[int, int]:
        line = bisect_right(self.starts, offset)
        return line, offset - self.starts[line - 1] + 1

    def offset(self, line: int, column: int) -> int:
        """Convert Lean's one-based line and zero-based Unicode column."""
        if line <= 0 or line > len(self.starts):
            return len(self.text)
        return min(self.starts[line - 1] + max(column, 0), len(self.text))

    def line(self, line: int) -> str:
        end = self.starts[line] - 1 if line < len(self.starts) else len(self.text)
        return self.text[self.starts[line - 1] : end]

    def token(self, start: int, end: int, kind: str = "symbol") -> Token:
        return Token(self.text[start:end], start, end, *self.at(start), kind)


@dataclass
class Lexed:
    tokens: list[Token] = field(default_factory=list)
    docs: list[Span] = field(default_factory=list)
    comments: list[Span] = field(default_factory=list)
    documents: list[Span] = field(default_factory=list)
    errors: list[tuple[int, str]] = field(default_factory=list)


@dataclass
class Semantic:
    version: str = ""
    declarations: list[tuple[int, bool]] = field(default_factory=list)
    terms: list[Span] = field(default_factory=list)
    skipped_actions: list[Span] = field(default_factory=list)
    data_tactics: set[int] = field(default_factory=set)
    unused_data_binders: set[int] = field(default_factory=set)
    proof_defaults: dict[int, bool] = field(default_factory=dict)
    program_holes: set[int] = field(default_factory=set)
    value_holes: set[int] = field(default_factory=set)
    guards: dict[int, int] = field(default_factory=dict)
    incomplete_guards: set[int] = field(default_factory=set)
    recursive_bindings: dict[int, tuple[int, bool]] = field(default_factory=dict)
    unresolved_recursions: set[int] = field(default_factory=set)
    incomplete_proof_ends: set[int] = field(default_factory=set)
    messages: list[dict] = field(default_factory=list)
    missing: int = 0
    references: dict[Span, str] = field(default_factory=dict)
    file_references: dict[Span, str] = field(default_factory=dict)


def _former_letter(t: Token) -> bool:
    """Letters and mathematical digits previously read as part of a name."""
    if t.kind != "symbol":
        return False
    c = t.value
    return c == "Σ'" or (len(c) == 1 and (c.isalpha() or "\U0001d49c" <= c <= "\U0001d7ff"))


def _word_end(tokens: list[Token], i: int) -> int:
    """Never cross a gap, a quoted name, or an erased region."""
    word = tokens[i]
    end = i + 1
    if not _former_letter(word) and (word.kind != "ident" or word.value.endswith("»")):
        return end
    while end < len(tokens) and tokens[end - 1].end == tokens[end].start:
        t = tokens[end]
        if not (
            _former_letter(t)
            or (t.kind == "ident" and not t.value.startswith("«"))
            or (t.kind == "number" and t.value.isdecimal())
        ):
            break
        end += 1
    return end


def report_words(tokens: list[Token]) -> list[Token]:
    """Retain pre-1.21 excerpts and finding identities for adjacent symbols.

    This presentation step runs only on projected tokens. Names, uses and
    proof boundaries always come from the compiler's identifier alphabet.
    """
    if not any(_former_letter(t) for t in tokens):
        return tokens
    words = []
    i = 0
    while i < len(tokens):
        t = tokens[i]
        end = _word_end(tokens, i)
        if end > i + 1 or _former_letter(t):
            t = replace(
                t,
                kind="ident",
                end=tokens[end - 1].end,
                value="".join(item.value for item in tokens[i:end]),
            )
        words.append(t)
        i = end
    return words


@dataclass
class Unit:
    """A command after projecting out known proof terms."""

    kind: str
    keyword: Token
    name: str
    tokens: list[Token]
    body_index: int
    public: bool = False
    documented: bool = False
    signature: bool = False
    excluded: list[Span] = field(default_factory=list)
    semantic: bool = False
    lines: int = 0
    literal_overrides: frozenset[str] = frozenset()
    name_token: Token | None = None
    mutual: int | None = None

    @cached_property
    def words(self) -> list[Token]:
        return report_words(self.tokens)

    @cached_property
    def has_document(self) -> bool:
        return any(token.omits_document for token in self.tokens)

    @property
    def body(self) -> list[Token]:
        return self.tokens[self.body_index :]

    @property
    def header(self) -> list[Token]:
        return self.tokens[: self.body_index]


@dataclass
class Program:
    source: Source
    units: list[Unit] = field(default_factory=list)
    guards: list[Unit] = field(default_factory=list)
    imports: list[Token] = field(default_factory=list)
    import_forms: dict[int, str] = field(default_factory=dict)
    proofs: list[Span] = field(default_factory=list)
    embedded: list[Span] = field(default_factory=list)
    documents: list[Span] = field(default_factory=list)
    errors: list[tuple[int, str]] = field(default_factory=list)
    unknown: list[int] = field(default_factory=list)
    uncertain: int = 0
    semantic: Semantic = field(default_factory=Semantic)
    operations: dict[int, str] = field(default_factory=dict)
    signature_holes: set[int] = field(default_factory=set)
    argument_defaults: set[int] = field(default_factory=set)
    local_tokens: set[int] = field(default_factory=set)
    open_labels: set[int] = field(default_factory=set)
    targets: dict[int, tuple[str, ...]] = field(default_factory=dict)


def merge_spans(spans: list[Span]) -> list[Span]:
    merged: list[Span] = []
    for start, end in sorted(spans):
        if start >= end:
            continue
        if merged and start <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(end, merged[-1][1]))
        else:
            merged.append((start, end))
    return merged


def within(spans: list[Span], tokens: list[Token]) -> list[Span]:
    """Select complete intervals in a sorted, disjoint span list."""
    first, end = tokens[0].start, tokens[-1].end
    a = bisect_right(spans, first, key=lambda span: span[1])
    b = bisect_left(spans, end, key=lambda span: span[0])
    return [(s, e) for s, e in spans[a:b] if first <= s and e <= end]


def contains(spans: list[Span], point: int) -> bool:
    """Membership in a sorted and merged collection."""
    i = bisect_right(spans, point, key=lambda s: s[0]) - 1
    return i >= 0 and point < spans[i][1]
