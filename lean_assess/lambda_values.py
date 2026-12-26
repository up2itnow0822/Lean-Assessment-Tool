"""Recognize a lambda with a tactic computing a program value."""

from .identifiers import canonical
from .model import Token
from .records import Projection
from .resolution import DATA
from .type_terms import codomain, lambda_arrow, typed_binders


def group_start(t: list[Token], i: int) -> int:
    while i < len(t) and t[i].value == "(":
        i += 1
    return i


def _exact_data(binders: list[Token], tactic: list[Token]) -> bool:
    """Recognize an exact application of a data callback bound by the lambda."""
    i = 0
    while i < len(tactic) and tactic[i].value in {"skip", ";", "{"}:
        i += 1
    if i == len(tactic) or tactic[i].value != "exact":
        return False
    i = group_start(tactic, i + 1)
    if i == len(tactic):
        return False
    expected = canonical(tactic[i].value)
    for name, typ in reversed(list(typed_binders(binders))):
        if canonical(name) == expected:
            result = codomain(typ)
            return bool(result and result[0] in DATA)
    return False


def lambda_value(n: Projection, first: int, data_result: bool) -> None:
    """Mark the direct tactic body, leaving nested proof goals untouched."""
    t = n.tokens
    first = group_start(t, first)
    while first < len(t) and t[first].value in {"fun", "λ"}:
        head = t[first + 1 : first + 97]
        arrow = lambda_arrow(head)
        if arrow is None:
            return
        first = group_start(t, first + arrow + 2)
        if first < len(t) and t[first].value == "by":
            if data_result or _exact_data(head[:arrow], t[first + 1 : first + 33]):
                n.argument(first, len(t), False)
            return
