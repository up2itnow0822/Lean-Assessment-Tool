"""Single-token prefixes of the three standard bracketed sequence literals."""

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


def receiver_end(term: list[Token], pairs: dict[int, int]) -> int:
    """An index or its optional marker belongs to the receiver of the next dot."""
    first = opener(term)
    end = pairs.get(first, first) + 1
    if index_at(term, pairs, end):
        end = pairs[end] + 1
        if end < len(term) and term[end].value in {"!", "?"}:
            end += 1
    return end
