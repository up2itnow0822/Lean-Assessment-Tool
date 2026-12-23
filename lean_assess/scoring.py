"""A deterministic rubric with auditable deductions and separate regression gates."""

from __future__ import annotations

import re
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


def _valid_score(value: object) -> bool:
    return value is None or (type(value) is int and 0 <= value <= 100)


def _fingerprints(items: list[dict]) -> set[str]:
    if not isinstance(items, list) or len(items) > 150000:
        raise ValueError("Malformed baseline findings")
    values = set()
    for item in items:
        if not isinstance(item, dict):
            raise ValueError("Malformed baseline item")
        value = item.get("fingerprint")
        if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{32}", value):
            raise ValueError("Malformed baseline fingerprint")
        if value in values:
            raise ValueError("Repeated baseline fingerprint")
        values.add(value)
    return values


def _baseline(report: dict, baseline: dict) -> tuple[set[str], int | None]:
    if not isinstance(baseline, dict) or baseline.get("schema") != report["schema"]:
        raise ValueError("Baseline must be a Lean Code Assesser v1 JSON report")
    if baseline.get("mode") != report["mode"] or baseline.get("policy") != report["policy"]:
        raise ValueError("Baseline policy and mode must match this run")
    try:
        before = _fingerprints(baseline["findings"])
        old_score = baseline["score"]["overall"]
        if not _valid_score(old_score):
            raise ValueError("Malformed baseline score")
    except (KeyError, TypeError) as exc:
        raise ValueError("Malformed baseline report") from exc
    return before, old_score


def compare(report: dict, baseline: dict) -> dict:
    before, old_score = _baseline(report, baseline)
    current = {d["fingerprint"] for d in report["findings"]}
    for d in report["findings"]:
        d["state"] = "retained" if d["fingerprint"] in before else "new"
    value = report["score"]["overall"]
    return {
        "new": len(current - before),
        "retained": len(current & before),
        "resolved": len(before - current),
        "resolved_fingerprints": sorted(before - current),
        "score_delta": value - old_score if old_score is not None and value is not None else None,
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
            reasons.append(f"{count} {qualifier}finding(s) at {fail_on} or higher")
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
