"""Text, Markdown, JSON and SARIF 2.1.0 serializers over one report."""

from __future__ import annotations

import html
import json
from urllib.parse import quote

from . import __version__
from .evidence import visible
from .rules import CATALOG, DIMENSIONS

NAME = "Lean Code Assesser"
LIMITS = {
    "source": "Source review only. No Lean code ran. Proof detection and literal warnings are heuristic. Lean has not checked types.",
    "trusted": "Trusted Lean elaboration. Imported code may run. Program diagnostics exclude recognized proofs.",
}


def number(value: int | None) -> str:
    return str(value) if value is not None else "N/A"


def _count(n: int, noun: str) -> str:
    return f"{n} {noun}" + ("" if n == 1 else "s")


def _summary(r: dict) -> str:
    s = r["summary"]
    parts = [
        _count(s["files"], "file"),
        _count(s["units"], "program unit"),
        _count(s["program_lines"], "program line"),
    ]
    proofs = _count(s["proofs_excluded"], "proof")
    embedded = _count(s["embedded_excluded"], "embedded region")
    return " · ".join([*parts, f"{proofs} and {embedded} excluded"])


def _changes(c: dict) -> list[str]:
    text = f"Baseline: {c['new']} new, {c['retained']} retained, {c['resolved']} resolved."
    if c["score_delta"] is not None:
        text += f" Score change {c['score_delta']:+d}."
    if c.get("missing_files") or c.get("added_files"):
        text += f" Scope changed. {c['out_of_scope']} out of scope. Score change unavailable."
    return [text]


def _scope_paths(c: dict | None) -> list[str]:
    result = []
    for key, title in (("missing_files", "Missing files"), ("added_files", "Added files")):
        if c and c.get(key):
            listed = ", ".join(c[key][:5])
            result.append(f"{title}: {listed}" + (" …" if len(c[key]) > 5 else ""))
    return result


def _directory_labels(r: dict) -> list[str]:
    m = r["modules"]
    labels = []
    for title, paths in (
        ("Source directories", r["policy"].get("source_roots")),
        ("No selected paths under", m.get("unmatched_source_roots")),
        ("Possible directories", m.get("source_root_hints")),
    ):
        if paths:
            labels.append(f"{title} · " + json.dumps(paths, ensure_ascii=False))
    return labels


def _unconfirmed(n: int) -> str:
    return (
        f"Evaluation unconfirmed for {_count(n, '#guard check')} with local recursion. "
        "Lean left a value unresolved. Move the helper to a separate def and rerun Lean."
    )


def _unconfirmed_paths(r: dict) -> list[str]:
    lines = []
    for f in r["files"]:
        if positions := f.get("unconfirmed_check_locations"):
            where = ", ".join(f"{line}:{column}" for line, column in positions)
            lines.append(f"Unconfirmed checks in {visible(f['path'])} at {where}")
    return lines


def _scope_notes(r: dict) -> list[str]:
    s = r["summary"]
    notes = [LIMITS[r["mode"]]]
    if checks := s.get("checks"):
        scope = (
            "Checks were not run." if r["mode"] == "source" else "Only reported failures are shown."
        )
        notes.append(f"{_count(checks, '#guard check')}. {scope}")
    if n := s.get("unconfirmed_checks"):
        notes.append(_unconfirmed(n))
    if not s["units"]:
        notes.append("No program units were detected. Scores are unavailable.")
    if s["uncertain_regions"]:
        notes.append(
            _count(s["uncertain_regions"], "nested tactic region") + " excluded conservatively."
        )
    if s["unknown_commands"]:
        notes.append(
            _count(s["unknown_commands"], "unrecognized or documentation section")
            + " outside scope."
        )
    return notes


def _notes(r: dict) -> list[str]:
    notes = _scope_notes(r)
    s = r["summary"]
    m = r["modules"]
    if s["files"] > 1 or r["policy"].get("source_roots"):
        notes.append(f"Direct local imports between program files · {m['local_edges']}")
    if m.get("source_root_hints"):
        notes.append(
            "Some imports may refer to other selected files. Check the possible directories and set --source-root for each library. Missing links can affect proof recognition."
        )
    if m.get("ambiguous_imports"):
        notes.append(f"Ambiguous module names left unresolved · {m['ambiguous_imports']}")
    if r["score"]["error_cap"] and s["units"]:
        notes.append("An error caps the affected dimension at 55 and the overall score at 69.")
    if r["policy"]["ignore"]:
        notes.append("Ignored rules: " + ", ".join(r["policy"]["ignore"]))
    if c := r["comparison"]:
        notes.extend(_changes(c))
    notes.extend(f"Gate failed: {reason}" for reason in r["gate"]["reasons"])
    return notes


def _text(r: dict) -> str:
    score = r["score"]
    lines = [f"{NAME} {__version__}   {number(score['overall'])} / 100", _summary(r), ""]
    for k in DIMENSIONS:
        lines.append(
            f"  {k.capitalize():14s} {number(score['dimensions'][k]):>3}"
            f"    weight {r['policy']['weights'][k]}"
        )
    lines.extend(
        [
            "",
            *_notes(r),
            *_unconfirmed_paths(r),
            *_directory_labels(r),
            *_scope_paths(r["comparison"]),
            "",
            _count(len(r["findings"]), "finding"),
        ]
    )
    for d in r["findings"]:
        pos = f"{d['path']}:{d['line']}:{d['column']}"
        state = "" if d["state"] == "observed" else f" ({d['state']})"
        lines.extend(
            [
                f"{pos}  {d['severity']} {d['rule']}{state}  {d['title']}  [{d['dimension']}]",
                f"  {d['declaration']} · {d['message']}",
                f"  {d['advice']}",
            ]
        )
    return "\n".join(visible(line) for line in lines) + "\n"


def _safe(text: str) -> str:
    return html.escape(visible(text), quote=False).replace("`", "&#96;").replace("|", "&#124;")


def _markdown(r: dict) -> str:
    s = r["score"]
    lines = [
        f"# {NAME} · {number(s['overall'])} / 100",
        "",
        _summary(r),
        "",
        "| Dimension | Score | Weight |",
        "| --- | ---: | ---: |",
    ]
    for k in DIMENSIONS:
        lines.append(
            f"| {k.capitalize()} | {number(s['dimensions'][k])} | {r['policy']['weights'][k]} |"
        )
    lines.extend(["", *(_safe(n) for n in _notes(r)), ""])
    # A file label can itself contain Markdown or an autolink. Keep it literal.
    for note in _unconfirmed_paths(r) + _directory_labels(r) + _scope_paths(r["comparison"]):
        lines.extend(["    " + visible(note), ""])
    lines.extend([f"## Findings ({len(r['findings'])})", ""])
    for d in r["findings"]:
        where = visible(f"{d['path']}:{d['line']}:{d['column']}")
        lines.extend(
            [
                f"### {d['rule']} · {d['title']}",
                "",
                f"{d['severity']} · {d['dimension']} · {d['state']}",
                "",
                "    " + where,
                "    " + visible(d["message"]),
                "",
                _safe(d["advice"]),
                "",
            ]
        )
    return "\n".join(lines) + "\n"


def _sarif_rule(rule) -> dict:
    return {
        "id": rule.id,
        "shortDescription": {"text": rule.title},
        "help": {"text": rule.advice},
        "defaultConfiguration": {"level": _level(rule.severity)},
        "properties": {"tags": [rule.dimension], "precision": rule.confidence},
    }


def _level(severity: str) -> str:
    return "note" if severity == "info" else severity


def _sarif_result(d: dict) -> dict:
    region = {"startLine": d["line"], "startColumn": d["column"], "endColumn": d["end_column"]}
    location = {"artifactLocation": {"uri": quote(d["path"], safe="/")}, "region": region}
    result = {
        "ruleId": d["rule"],
        "level": _level(d["severity"]),
        "message": {"text": f"{d['message']} {d['advice']}"},
        "locations": [{"physicalLocation": location}],
        "partialFingerprints": {"leanAssesser/v1": d["fingerprint"]},
        "properties": {"declaration": d["declaration"], "evidence": d["evidence"]},
    }
    if d["state"] != "observed":
        result["baselineState"] = "unchanged" if d["state"] == "retained" else "new"
    return result


def sarif(r: dict) -> dict:
    driver = {"name": NAME, "version": __version__, "rules": [_sarif_rule(x) for x in CATALOG]}
    run = {
        "tool": {"driver": driver},
        "columnKind": "unicodeCodePoints",
        "results": [_sarif_result(d) for d in r["findings"]],
        "properties": {"assessmentMode": r["mode"], "scores": r["score"], "scope": r["summary"]},
    }
    run["properties"]["modules"] = r["modules"]
    if n := r["summary"].get("unconfirmed_checks"):
        run["properties"]["unconfirmedChecks"] = {
            "message": _unconfirmed(n),
            "locations": [
                {"path": f["path"], "positions": f["unconfirmed_check_locations"]}
                for f in r["files"]
                if f.get("unconfirmed_check_locations")
            ],
        }
    if roots := r["policy"].get("source_roots"):
        run["properties"]["sourceRoots"] = roots
    if r["comparison"]:
        run["properties"]["comparison"] = r["comparison"]
    return {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [run],
    }


def render(report: dict, kind: str) -> str:
    if kind == "text":
        return _text(report)
    if kind == "markdown":
        return _markdown(report)
    if kind in {"json", "sarif"}:
        data = sarif(report) if kind == "sarif" else report
        return json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    if kind == "html":
        from .web import page

        return page(report)
    raise ValueError("Unknown output format")
