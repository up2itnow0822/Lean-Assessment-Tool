"""Single-token prefixes of the three standard bracketed sequence literals."""

from collections.abc import Iterator

from .model import Token

PREFIXES = {"#": "Array", "#v": "Vector"}


def opener(tokens: list[Token], first: int = 0) -> int:
    """Return the index of the bracket, or the original position for other terms."""
    if (
        first + 1 < len(tokens)
        and tokens[first].value in PREFIXES
        and tokens[first + 1].value == "["
        and tokens[first].end == tokens[first + 1].start
    ):
        return first + 1
    return first


def prefix(tokens: list[Token], bracket: int) -> str:
    """A preceding identifier only belongs to the literal when joined to [."""
    if bracket and opener(tokens, bracket - 1) == bracket:
        return tokens[bracket - 1].value
    return ""


def index_at(tokens: list[Token], pairs: dict[int, int], i: int) -> bool:
    """A space before a bracket starts an argument, as in opt.getD []."""
    return (
        i in pairs
        and 0 < i < len(tokens)
        and tokens[i].value == "["
        and tokens[i - 1].end == tokens[i].start
    )


def _bound_end(term: list[Token], pairs: dict[int, int], mark: int) -> int:
    """The proof in xs[i]'h belongs to the lookup, including a grouped tactic."""
    proof = mark + 1
    if proof >= len(term):
        return mark
    if term[proof].value == "?":
        proof += 1
    if proof in pairs:
        return pairs[proof] + 1
    if proof < len(term) and term[proof].kind == "ident":
        return proof + 1
    return mark


def indices(term: list[Token], pairs: dict[int, int], end: int) -> Iterator[tuple[int, str]]:
    """Each adjacent index has its own optional marker, as in bins[i]![j]?."""
    while index_at(term, pairs, end):
        end = pairs[end] + 1
        marker = ""
        if end < len(term) and term[end - 1].end == term[end].start:
            if term[end].value in {"!", "?"}:
                marker = term[end].value
                end += 1
            elif term[end].value == "'":
                end = _bound_end(term, pairs, end)
        yield end, marker


def index_base(term: list[Token], pairs: dict[int, int], start: int) -> int:
    """Find the receiver of the last index group, as in rows[i].reverse[j]?."""
    selected = end = start
    while end < len(term):
        if index_at(term, pairs, end):
            selected = end
            for stop, _ in indices(term, pairs, end):
                end = stop
        if end + 1 >= len(term) or term[end].value != ".":
            break
        if term[end + 1].kind not in {"ident", "number"}:
            break
        end += 2
    return selected


def receiver_end(term: list[Token], pairs: dict[int, int]) -> int:
    """All indices belong to the receiver of the next dot."""
    first = opener(term)
    end = index_base(term, pairs, pairs.get(first, first) + 1)
    for stop, _ in indices(term, pairs, end):
        end = stop
    return end
