"""Check eligible origins in a saved comparison without trusting file paths or running Lean."""

from __future__ import annotations

from collections import defaultdict

from .syntax import NAMED_PROGRAMS

Position = tuple[int, int]
Range = tuple[Position, Position]
MAX_POSITION = 2**53 - 1  # Saved reports must also be readable in the browser.


def _require(condition: bool) -> None:
    if not condition:
        raise ValueError("Baseline move key belongs to a different or invalid program location")


def _positive(value: int) -> int:
    _require(type(value) is int and 1 <= value <= MAX_POSITION)
    return value


def _list(value: list) -> list:
    _require(isinstance(value, list))
    return value


def _exclusions(file: dict) -> list[Range]:
    ranges: list[Range] = []
    for span in _list(file["proof_ranges"]):
        _require(isinstance(span, list) and len(span) == 2)
        first, last = map(_positive, span)
        _require(first <= last)
        # Either end can share a line with a program. No columns were recorded.
        if first + 1 < last:
            ranges.append(((first + 1, 1), (last, 1)))
    for span in _list(file["embedded_ranges"]):
        _require(isinstance(span, list) and len(span) == 4)
        a, b, c, d = map(_positive, span)
        _require((a, b) < (c, d))
        ranges.append(((a, b), (c, d)))
    return sorted(ranges)


def _named(file: dict) -> list[tuple[int, str, int]]:
    records = []
    previous = 0
    for unit in _list(file["declarations"]):
        _require(isinstance(unit, dict))
        name, kind = unit["name"], unit["kind"]
        _require(isinstance(name, str) and isinstance(kind, str))
        line, end = _positive(unit["line"]), _positive(unit["end_line"])
        start = _positive(unit.get("prefix_line", line))
        _require(previous <= start <= line <= end)
        previous = line
        if name and not name.startswith("<") and kind in NAMED_PROGRAMS:
            records.append((start, name, end))
    return records


def _check_file(file: dict, observations: list[tuple[Position, str]]) -> None:
    # Keep duplicate names and overlapping lines linear after ordering the events.
    declarations = iter(_named(file))
    ranges = iter(_exclusions(file))
    current = next(declarations, None)
    excluded = next(ranges, None)
    ends: dict[str, int] = {}
    for point, name in sorted(observations):
        while current and current[0] <= point[0]:
            _, label, end = current
            ends[label] = max(ends.get(label, 0), end)
            current = next(declarations, None)
        _require(point[0] <= ends.get(name, 0))
        while excluded and excluded[1] <= point:
            excluded = next(ranges, None)
        _require(not excluded or point < excluded[0])


def check_move_locations(baseline: dict) -> None:
    """Check all supplied keys, including ones that have yet to find a match."""
    grouped: dict[str, list[tuple[Position, str]]] = defaultdict(list)
    for item in baseline["findings"]:
        if "move_key" in item:
            point = (item["line"], _positive(item["column"]))
            _require(isinstance(item["declaration"], str))
            grouped[item["path"]].append((point, item["declaration"]))
    for file in baseline["files"]:
        if rows := grouped.get(file["path"]):
            _check_file(file, rows)
