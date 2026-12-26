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
