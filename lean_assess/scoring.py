"""A deterministic rubric with auditable deductions and separate regression gates."""

from __future__ import annotations

from collections import Counter, defaultdict

from .policy import Policy
from .rules import DIMENSIONS, SEVERITIES

COST = {"error": 45, "warning": 12, "info": 4}
CONFIDENCE = {"high": 1.0, "medium": 0.8, "low": 0.5}


def score(findings: list[dict], units: int, policy: Policy) -> dict:
    counts = Counter(d["severity"] for d in findings)
    tally = defaultdict(float)
    errors = set()
    for d in findings:
        dimension = d["dimension"]
        tally[dimension] += COST[d["severity"]] * CONFIDENCE[d["confidence"]]
        if d["severity"] == "error":
            errors.add(dimension)
    divisor = max(1, units / 5)
    scores = {}
    for key in DIMENSIONS:
        value = max(0, 100 - round(tally[key] / divisor))
        scores[key] = min(value, 55 if key in errors else 100) if units else None
    overall = None
    if units:
        overall = round(
            sum(policy.weights[k] * scores[k] for k in DIMENSIONS) / sum(policy.weights.values())
        )
        if errors:
            overall = min(69, overall)
    return {
        "overall": overall,
        "dimensions": scores,
        "severity": {s: counts[s] for s in SEVERITIES},
        "penalties": {k: round(tally[k], 2) for k in DIMENSIONS},
        "divisor": round(divisor, 5),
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
