"""Strict explicit policy. A scanned tree can never opt itself into trusted mode."""

from __future__ import annotations

import tomllib
import unicodedata
from dataclasses import asdict, dataclass, field, fields
from pathlib import Path

from .layout import normalize_roots
from .local_io import read_bytes
from .rules import DIMENSIONS, RULES

DEFAULT_WEIGHTS: dict[str, int] = dict(zip(DIMENSIONS, (30, 12, 10, 20, 16, 12), strict=True))
BOUNDS = {
    "line_length": (20, 1000),
    "declaration_lines": (1, 10000),
    "decisions": (1, 1000),
    "parameters": (1, 100),
    "duplicate_tokens": (5, 1000),
    "cohesion_minimum": (3, 1000),
    "dependencies": (1, 1000),
    "public_limit": (1, 1000),
}


@dataclass(frozen=True)
class Policy:
    weights: dict[str, int] = field(default_factory=lambda: DEFAULT_WEIGHTS.copy())
    line_length: int = 100
    declaration_lines: int = 50
    decisions: int = 12
    parameters: int = 6
    duplicate_tokens: int = 14
    cohesion_minimum: int = 8
    dependencies: int = 10
    public_limit: int = 40
    ignore: tuple[str, ...] = ()
    exclude: tuple[str, ...] = ()
    source_roots: tuple[str, ...] = ()

    def __post_init__(self):
        for name, (low, high) in BOUNDS.items():
            value = getattr(self, name)
            if type(value) is not int or not low <= value <= high:
                raise ValueError(f"{name} must be an integer in {low}..{high}")
        if not isinstance(self.weights, dict) or self.weights.keys() != DEFAULT_WEIGHTS.keys():
            raise ValueError("Every dimension needs a weight")
        if any(type(w) is not int or not 1 <= w <= 1000 for w in self.weights.values()):
            raise ValueError("Weights must be integers from 1 to 1000")
        self._check_filters()
        object.__setattr__(self, "source_roots", normalize_roots(self.source_roots))

    def _check_filters(self):
        for key in ("ignore", "exclude"):
            items = getattr(self, key)
            if not isinstance(items, (list, tuple)) or not all(
                isinstance(x, str) and x for x in items
            ):
                raise ValueError(f"{key} must be a list of nonempty strings")
        if any(
            unicodedata.category(c) in {"Cc", "Cs", "Cf", "Zl", "Zp"}
            for pattern in self.exclude
            for c in pattern
        ):
            raise ValueError("Exclusion patterns cannot contain control characters")
        if unknown := set(self.ignore) - set(RULES):
            raise ValueError(f"Unknown rule IDs: {sorted(unknown)}")

    def describe(self) -> dict:
        settings = {**asdict(self), "ignore": list(self.ignore), "exclude": list(self.exclude)}
        if self.source_roots:
            settings["source_roots"] = list(self.source_roots)
        else:
            # Preserve the v1 baseline policy of projects using conventional paths.
            settings.pop("source_roots")
        return settings


def read_policy(path: Path | None) -> Policy:
    if not path:
        return Policy()
    data = tomllib.loads(read_bytes(path, 65536).decode("utf-8"))
    if unknown := set(data) - {f.name for f in fields(Policy)}:
        raise ValueError(f"Unknown policy keys: {sorted(unknown)}")
    if "weights" in data:
        if not isinstance(data["weights"], dict):
            raise ValueError("weights must be a table")
        data["weights"] = DEFAULT_WEIGHTS | data["weights"]
    return Policy(**data)
