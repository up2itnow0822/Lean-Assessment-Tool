"""Public API. The offline engine has no compiler, network or filesystem dependency."""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable

from . import __version__
from .checks import check_safety
from .cohesion import check_cohesion, module_graph
from .comparison import compare
from .evidence import Emitter, check_file_count, visible
from .formatting import check_layout
from .model import Program, Source
from .policy import Policy
from .proofs import project_sources
from .readability import check_readability
from .rules import SEVERITIES
from .scoring import gate, score

SCHEMA = "lean-code-assesser/v1"


def _file(program: Program, policy: Policy, findings: list[dict]) -> dict:
    out = Emitter(program, policy)
    check_safety(out)
    check_layout(out)
    rows = check_readability(out)
    graph = check_cohesion(out, rows)
    findings.extend(out.findings)
    src = program.source
    shared = sum(
        a.tokens[-1].line == b.tokens[0].line
        for a, b in zip(program.units, program.units[1:], strict=False)
    )
    return {
        "path": src.path,
        "units": len(rows),
        **({"checks": len(program.guards)} if program.guards else {}),
        **(
            {"unconfirmed_check_locations": out.unconfirmed_checks}
            if out.unconfirmed_checks
            else {}
        ),
        "program_lines": sum(u.lines for u in program.units) - shared,
        "proofs_excluded": len(program.proofs),
        "embedded_excluded": len(program.embedded),
        "proof_ranges": [[src.at(a)[0], src.at(b - 1)[0]] for a, b in program.proofs],
        "embedded_ranges": [[*src.at(a), *src.at(b)] for a, b in program.embedded],
        "uncertain_regions": program.uncertain,
        "unknown_commands": program.unknown,
        "imports": [{"name": t.value, "line": t.line, "column": t.column} for t in program.imports],
        "local_imports": [],
        "cohesion": graph,
        "declarations": rows,
        "compiler": {
            "version": program.semantic.version or None,
            "unclassified": program.semantic.missing,
            "classified_units": sum(u.semantic for u in program.units),
        },
    }


def _summary(files: list[dict], findings: list[dict], policy: Policy) -> dict:
    by_file = defaultdict(list)
    for d in findings:
        by_file[d["path"]].append(d)
    for row in files:
        items = by_file[row["path"]]
        # Include findings added by the cross-file graph after individual checks.
        check_file_count(row["path"], len(items))
        row["score"] = score(items, row["units"], policy)
        row["finding_count"] = len(items)
    metrics = (
        "units",
        "program_lines",
        "proofs_excluded",
        "embedded_excluded",
        "uncertain_regions",
    )
    checks = sum(f.get("checks", 0) for f in files)
    unconfirmed = sum(len(f.get("unconfirmed_check_locations", ())) for f in files)
    return {
        "files": len(files),
        **({"checks": checks} if checks else {}),
        **({"unconfirmed_checks": unconfirmed} if unconfirmed else {}),
        "scored_files": sum(f["units"] > 0 for f in files),
        "findings": len(findings),
        "unknown_commands": sum(len(f["unknown_commands"]) for f in files),
        **{key: sum(row[key] for row in files) for key in metrics},
    }


def _prepare(files: list[dict], findings: list[dict]) -> None:
    if len(findings) > 150000:
        raise ValueError("Report exceeds 150,000 findings. Scan a smaller scope.")
    for f in files:
        for row in f["declarations"]:
            row["name"] = visible(row["name"])
            row["references"] = [visible(ref) for ref in row["references"]]
        for imp in f["imports"]:
            imp["name"] = visible(imp["name"])


def assess_programs(
    programs: Iterable[Program], policy: Policy, baseline: dict | None = None
) -> dict:
    files, findings = [], []
    for p in programs:
        files.append(_file(p, policy, findings))
        if len(findings) > 150000:
            raise ValueError("Report exceeds 150,000 findings. Scan a smaller scope.")
    if not files:
        raise ValueError("No Lean files in scope")
    files.sort(key=lambda f: f["path"])
    if len({f["path"] for f in files}) != len(files):
        raise ValueError("Input paths must be unique")
    modules = module_graph(files, findings, policy.ignore, policy.source_roots)
    _prepare(files, findings)
    findings.sort(
        key=lambda d: (
            SEVERITIES.index(d["severity"]),
            d["path"],
            d["line"],
            d["column"],
            d["rule"],
        )
    )
    totals = _summary(files, findings, policy)
    mode = "trusted" if all(f["compiler"]["version"] for f in files) else "source"
    report = {
        "schema": SCHEMA,
        "version": __version__,
        "mode": mode,
        "policy": policy.describe(),
        "score": score(findings, totals["units"], policy),
        "summary": totals,
        "modules": modules,
        "files": files,
        "findings": findings,
        "comparison": None,
    }
    if baseline is not None:
        report["comparison"] = compare(report, baseline)
    report["gate"] = gate(report)
    return report


def assess(
    sources: dict[str, str], policy: Policy | None = None, baseline: dict | None = None
) -> dict:
    """Review supplied programs without executing code or loading external imports."""
    policy = policy or Policy()
    programs = project_sources(
        (Source(path, text) for path, text in sources.items()), policy.source_roots
    )
    return assess_programs(programs, policy, baseline)
