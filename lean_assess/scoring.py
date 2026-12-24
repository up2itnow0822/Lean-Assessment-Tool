"""A deterministic rubric with auditable deductions and separate regression gates."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction

from .policy import Policy
from .rules import DIMENSIONS, SEVERITIES

COST = {"error": 45, "warning": 12, "info": 4}
CONFIDENCE_TENTHS = {"high": 10, "medium": 8, "low": 5}
CONFIDENCE = {label: value / 10 for label, value in CONFIDENCE_TENTHS.items()}


def score(findings: list[dict], units: int, policy: Policy) -> dict:
    counts = Counter(d["severity"] for d in findings)
    tenths: Counter[str] = Counter()
    errors = set()
    for d in findings:
        dimension = d["dimension"]
        tenths[dimension] += COST[d["severity"]] * CONFIDENCE_TENTHS[d["confidence"]]
        if d["severity"] == "error":
            errors.add(dimension)
    # (tenths / 10) / (max(5, units) / 5). Keep exact halves until round().
    denominator = 2 * max(5, units)
    scores = {}
    for key in DIMENSIONS:
        value = max(0, 100 - round(Fraction(tenths[key], denominator)))
        scores[key] = min(value, 55 if key in errors else 100) if units else None
    overall = None
    if units:
        weighted = sum(policy.weights[k] * scores[k] for k in DIMENSIONS)
        overall = round(Fraction(weighted, sum(policy.weights.values())))
        if errors:
            overall = min(69, overall)
    return {
        "overall": overall,
        "dimensions": scores,
        "severity": {s: counts[s] for s in SEVERITIES},
        "penalties": {k: tenths[k] / 10 for k in DIMENSIONS},
        "divisor": max(1, units / 5),
        "error_cap": bool(errors),
    }


def gate(
    report: dict,
    *,
    fail_on: str = "never",
    minimum: int = 0,
    thresholds: dict[str, int] | None = None,
) -> dict:
    reasons = []
    if fail_on != "never":
        levels = SEVERITIES[: SEVERITIES.index(fail_on) + 1]
        count = sum(
            d["severity"] in levels and d["state"] != "retained" for d in report["findings"]
        )
        if count:
            qualifier = "new " if report["comparison"] else ""
            noun = "finding" if count == 1 else "findings"
            reasons.append(f"{count} {qualifier}{noun} at {fail_on} or higher")
    scores = report["score"]
    actual = {**scores["dimensions"], "overall": scores["overall"]}
    reasons.extend(_below(actual, {"overall": minimum, **(thresholds or {})}))
    return {
        "passed": not reasons,
        "reasons": reasons,
        "fail_on": fail_on,
        "minimum": minimum,
        "thresholds": thresholds or {},
    }


def _below(actual: dict, targets: dict) -> list[str]:
    reasons = []
    for key, target in targets.items():
        if target and (actual[key] is None or actual[key] < target):
            value = "unscored" if actual[key] is None else actual[key]
            reasons.append(f"{key} is {value}, minimum {target}")
    return reasons
