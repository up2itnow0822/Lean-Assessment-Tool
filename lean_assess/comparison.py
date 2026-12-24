"""Compare observations only on comparable source paths. Never infer repairs from omitted files."""

from __future__ import annotations

import re
from collections.abc import Iterable

from .evidence import visible
from .locations import MAX_POSITION, check_move_locations


class EditorSummary(dict):
    """Prior observations from the live editor, which sends no historical source or file spans."""


def _paths(files: list[dict]) -> set[str]:
    if not isinstance(files, list) or not 1 <= len(files) <= 20000:
        raise ValueError("Malformed baseline files")
    paths: set[str] = set()
    for item in files:
        path = item.get("path") if isinstance(item, dict) else None
        if not isinstance(path, str) or not path or visible(path) != path:
            raise ValueError("Invalid baseline path")
        path.encode("utf-8")
        if path in paths:
            raise ValueError("Repeated baseline path")
        paths.add(path)
    return paths


def _reference(item: dict, paths: set[str]) -> dict:
    path, line, rule = item.get("path"), item.get("line"), item.get("rule")
    if not isinstance(path, str) or path not in paths:
        raise ValueError("Finding outside the baseline files")
    if type(line) is not int or not 1 <= line <= MAX_POSITION:
        raise ValueError("Malformed baseline line")
    if not isinstance(rule, str) or not re.fullmatch(r"[A-Z]{3}[0-9]{3}", rule):
        raise ValueError("Malformed baseline rule")
    ref = {"path": path, "line": line, "rule": rule, "fingerprint": item["fingerprint"]}
    if "move_key" in item:
        key = item["move_key"]
        if not isinstance(key, str) or not re.fullmatch(r"[0-9a-f]{32}", key):
            raise ValueError("Malformed baseline move key")
        ref["move_key"] = key
    return ref


def _observations(items: list[dict], paths: set[str]) -> dict[str, dict]:
    if not isinstance(items, list) or len(items) > 150000:
        raise ValueError("Malformed baseline findings")
    values = {}
    for item in items:
        if not isinstance(item, dict):
            raise ValueError("Malformed baseline item")
        value = item.get("fingerprint")
        if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{32}", value):
            raise ValueError("Malformed baseline fingerprint")
        if value in values:
            raise ValueError("Repeated baseline fingerprint")
        values[value] = _reference(item, paths)
    return values


def _baseline(report: dict, baseline: dict) -> tuple[set[str], dict[str, dict], int | None]:
    if not isinstance(baseline, dict) or baseline.get("schema") != report["schema"]:
        raise ValueError("Baseline must be a Lean Assessment Tool v1 JSON report")
    if baseline.get("mode") != report["mode"] or baseline.get("policy") != report["policy"]:
        raise ValueError("Baseline policy and mode must match this run")
    try:
        paths = _paths(baseline["files"])
        before = _observations(baseline["findings"], paths)
        if not isinstance(baseline, EditorSummary):
            check_move_locations(baseline)
        old = baseline["score"]["overall"]
        if old is not None and (type(old) is not int or not 0 <= old <= 100):
            raise ValueError("Malformed baseline score")
    except (KeyError, TypeError) as exc:
        raise ValueError("Malformed baseline report") from exc
    return paths, before, old


def _classify(report: dict, before: dict[str, dict]) -> None:
    for d in report["findings"]:
        previous = before.get(d["fingerprint"])
        if previous and (d["path"], d["rule"]) != (previous["path"], previous["rule"]):
            raise ValueError("Baseline fingerprint belongs to a different path or rule")
        d["state"] = "retained" if previous else "new"


def _unique(items: Iterable[dict]) -> dict[str, dict | None]:
    """A second candidate on either side disqualifies the entire key."""
    found: dict[str, dict | None] = {}
    for item in items:
        if key := item.get("move_key"):
            found[key] = None if key in found else item
    return found


def _moves(findings: list[dict], absent: Iterable[dict]) -> list[dict]:
    # Path comparisons have priority. A possible move never changes their outcome.
    previous = _unique(absent)
    candidates = _unique(d for d in findings if d["state"] == "new")
    result = []
    for key, current in candidates.items():
        old = previous.get(key)
        if not current or not old or current["path"] == old["path"]:
            continue
        if old["rule"] == current["rule"]:
            result.append({"previous": old, "current": current["fingerprint"]})
    return result


def _location(reference: dict) -> dict:
    return {k: reference[k] for k in ("path", "line", "rule", "fingerprint")}


def compare(report: dict, baseline: dict) -> dict:
    paths, before, old_score = _baseline(report, baseline)
    scope = {file["path"] for file in report["files"]}
    current = {d["fingerprint"] for d in report["findings"]}
    _classify(report, before)
    missing = paths - scope
    absent = before.keys() - current
    resolved = sorted(fp for fp in absent if before[fp]["path"] not in missing)
    value = report["score"]["overall"]
    delta = None
    if paths == scope and value is not None and old_score is not None:
        delta = value - old_score
    hints = _moves(report["findings"], (before[fp] for fp in absent))
    return {
        "new": len(current - before.keys()),
        "retained": len(current & before.keys()),
        "resolved": len(resolved),
        "resolved_fingerprints": resolved,
        "resolved_findings": [_location(before[fp]) for fp in resolved],
        **({"possible_moves": hints} if hints else {}),
        "out_of_scope": len(absent) - len(resolved),
        "missing_files": sorted(missing),
        "added_files": sorted(scope - paths),
        "score_delta": delta,
    }
