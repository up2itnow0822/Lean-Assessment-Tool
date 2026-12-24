"""Cross-check the complete project scan against a defined sample of compiled names.

The sample is selected from Lean's records and source spelling, independently of
the assessment. Never count an absent source declaration as agreement.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from collections.abc import Iterable
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.identifiers import canonical
from lean_assess.inputs import read_sources
from tools.header_study import ROOTS

ORACLE = Path(__file__).with_name("LibraryOracle.lean").resolve()
INTRO = re.compile(
    r"(?:^|\s)(def|abbrev|axiom|opaque|theorem|inductive|class|instance|structure)\s*$"
)


def reference(oracle: Path = ORACLE) -> list[dict]:
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("The comparison requires Lean 4.38.0-rc2")
    env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
    with tempfile.TemporaryDirectory() as wd:
        output = subprocess.run(
            [lean, "--run", str(oracle)],
            cwd=wd,
            env=env,
            check=True,
            text=True,
            encoding="utf-8",
            stdout=subprocess.PIPE,
            timeout=180,
        )
    return [json.loads(line) for line in output.stdout.splitlines()]


def spelling(entry: dict, lines: list[str]) -> str | None:
    """Select a name immediately after its keyword, or an anonymous instance."""
    n = entry["line"]
    if n != entry["endLine"] or not 1 <= n <= len(lines):
        return None
    line, column = lines[n - 1], entry["column"]
    word = line[column : entry["endColumn"]]
    before = line[:column]
    if word == "instance":
        # The selection range of a generated elimination function can point
        # at a constructor whose name also happens to be 'instance'.
        return None if before.rstrip().endswith("|") else "instance"
    if not word or not (intro := INTRO.search(before)):
        return None
    name = "." + canonical(entry["name"])
    return intro[1] if name.endswith("." + canonical(word).removeprefix("_root_.")) else None


def select(rows: list[dict], source: str, counts: Counter) -> Iterable[tuple[str, dict]]:
    lines = source.split("\n")
    positions = defaultdict(list)
    for entry in rows:
        kind = spelling(entry, lines)
        if kind is None:
            counts["other_spellings_or_generated"] += 1
        else:
            positions[entry["line"], entry["column"]].append((kind, entry))
    for _, candidates in sorted(positions.items()):
        if len(candidates) != 1:
            counts["ambiguous"] += len(candidates)
        else:
            yield candidates[0]


def compare(entry: dict, file: dict) -> str | None:
    line = entry["line"]
    proof = any(a <= line <= b for a, b in file["proof_ranges"])
    code = [u for u in file["declarations"] if u["line"] == line]
    hits = len(code) + int(proof)
    if hits == 0:
        return "missing"
    if hits > 1:
        return "overlap"
    if proof != entry["proof"]:
        return "classification"
    if (
        code
        and code[0]["name"] != "<instance>"
        and canonical(code[0]["name"]) != canonical(entry["name"])
    ):
        return "name"
    return None


def study(sources: dict[str, str], records: list[dict], report: dict) -> dict:
    files = {f["path"]: f for f in report["files"]}
    if files.keys() != sources.keys() or report["mode"] != "source":
        raise ValueError("Expected a complete source-only report for the pinned checkout")
    modules = defaultdict(list)
    for entry in records:
        path = entry["origin"].replace(".", "/") + ".lean"
        modules[path].append(entry)
    counts = Counter()
    keywords = Counter()
    mismatches = []
    covered = set()
    for path, entries in sorted(modules.items()):
        if path not in files:
            counts["outside_project"] += len(entries)
            continue
        for kind, row in select(entries, sources[path], counts):
            covered.add(path)
            keywords[kind] += 1
            counts["proofs" if row["proof"] else "programs"] += 1
            if issue := compare(row, files[path]):
                mismatches.append({**row, "issue": issue})
    if sum(counts.values()) != len(records):
        raise ValueError("Lost reference records")
    return {
        "version": report["version"],
        "source_files": len(files),
        "records": len(records),
        "sampled_files": len(covered),
        "counts": dict(sorted(counts.items())),
        "keywords": dict(sorted(keywords.items())),
        "compared": sum(keywords.values()),
        "mismatches": mismatches,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--trusted-reference", type=Path, required=True, help="Lean v4.38.0-rc2 checkout"
    )
    parser.add_argument("--report", type=Path, help="Compare an existing full project JSON report")
    args = parser.parse_args()
    root = args.trusted_reference.resolve() / "src"
    sources = {s.path: s.text for s in read_sources([str(root / d) for d in ROOTS], (), root)}
    report = json.loads(args.report.read_text(encoding="utf-8")) if args.report else assess(sources)
    result = study(sources, reference(), report)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    incomplete = not all(result["counts"].get(k) for k in ("programs", "proofs"))
    return int(bool(result["mismatches"]) or incomplete)


if __name__ == "__main__":
    raise SystemExit(main())
