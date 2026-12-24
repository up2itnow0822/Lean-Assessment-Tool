"""JSON file selections and deliberately inconsistent variants for browser checks."""

import json

from playwright.sync_api import FilePayload


def payload(data: bytes, name="saved.json") -> FilePayload:
    return {"name": name, "mimeType": "application/json", "buffer": data}


def encoded(report: dict) -> bytes:
    return json.dumps(report, ensure_ascii=True, indent=1).encode()


def invalid_files(record):
    raw = encoded(record)
    yield payload(raw, "same.lean"), ".json file"
    yield payload(b"\xff"), "UTF-8"
    yield payload(b'{ "a":'), "not valid JSON"
    yield payload(b"[" * 17 + b"]" * 17), "too complex"
    yield payload(b'{"schema":"unknown"}'), "Unknown report"
    yield payload(b'{"__proto__":{},' + raw[1:]), "Unsupported report fields"
    yield payload(b'{"vers\\u0069on":"1.1.0",' + raw[1:]), "Duplicate fields"
    for field, value, reason in (
        ("version", "2.0.0", "unmodified"),
        ("files.0.path", "\u202eevil.lean", "hidden controls"),
        ("findings.0.path", "Ghost.lean", "disagree"),
        ("findings.0.column", 0, "unmodified"),
        ("findings.0.severity", "other", "unmodified"),
        ("findings.0.evidence", "compiler", "disagree"),
        ("files.0.compiler.version", "4.38", "disagree"),
        ("files.0.proof_ranges", [[1]], "unmodified"),
        ("score.overall", 101, "unmodified"),
        ("score.dimensions.clarity", None, "disagree"),
        ("summary.files", 2, "disagree"),
        ("summary.checks", 1, "disagree"),
        ("files.0.checks", 1, "disagree"),
        ("findings.0.rule", "COR011", "disagree"),
        ("policy.weights.security", False, "unmodified"),
        ("gate.fail_on", "error", "disagree"),
    ):
        yield payload(encoded(changed(record, field, value))), reason


def inconsistent_records(revised):
    for field, value in (
        ("files.0.declarations.0.end_line", 1),
        ("files.0.declarations.1.references", ["Missing"]),
        ("files.0.cohesion.groups", 2),
        ("files.0.cohesion.largest_group", 1),
        ("files.1.score.penalties.correctness", 1),
        ("score.overall", 58),
        ("score.dimensions.correctness", 99),
        ("score.divisor", 2),
        ("modules.cycle_groups", [["Absent.lean"]]),
        ("modules.cycle_groups", [["A.lean"]]),
        ("modules.unmatched_source_roots", ["unused"]),
        ("comparison.score_delta", 75),
        ("comparison.score_delta", -42),
        ("comparison.resolved_findings.0.path", "Absent.lean"),
    ):
        yield field, changed(revised, field, value)
    for path in ("A.lean", "B.lean"):
        item = changed(revised, "comparison.added_files", [path])
        item["comparison"]["score_delta"] = None
        yield "retained on added file", item
    # Only a resolved finding is left on the newly claimed path.
    item = changed(revised, "comparison.added_files", ["A.lean"])
    item["comparison"]["score_delta"] = None
    for d in item["findings"]:
        if d["path"] == "A.lean":
            d["state"] = "new"
            item["comparison"]["new"] += 1
            item["comparison"]["retained"] -= 1
    yield "resolved on added file", item


def changed(record, field, value):
    copy = json.loads(encoded(record))
    parts = field.split(".")
    item = copy
    for part in parts[:-1]:
        item = item[int(part) if part.isdigit() else part]
    item[parts[-1]] = value
    return copy
