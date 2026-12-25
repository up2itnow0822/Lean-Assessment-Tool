"""Measure program inclusion and proof exclusion at the public report boundary."""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from collections.abc import Iterable
from pathlib import Path

from lean_assess import __version__
from lean_assess.engine import assess
from lean_assess.inputs import read_sources


def snapshot(texts: dict[str, str]) -> str:
    record = hashlib.sha256()
    for path in sorted(texts, key=Path):
        digest = hashlib.sha256(texts[path].encode("utf-8")).hexdigest()
        record.update(f"{digest}  {path}\n".encode())
    return record.hexdigest()


def measure(files: Iterable[dict], labels: dict) -> dict:
    """Check every command in both directions. Require an explicit range for a proof."""
    counts: Counter[str] = Counter()
    differences = []
    for file in files:
        path = file["path"]
        counts["files"] += 1
        expected = labels.get(path, {})
        programs = set(expected.get("program", []))
        proofs = set(expected.get("proof", []))
        comments = set(expected.get("non-command", []))
        reported = [u["line"] for u in file["declarations"] if u["kind"] == "example"]
        visible = set(reported)
        erased = {i for i in programs | proofs if any(a <= i <= b for a, b in file["proof_ranges"])}
        if programs != visible or proofs != erased or len(visible) != len(reported):
            differences.append(
                {
                    "path": path,
                    "missing_programs": sorted(programs - visible),
                    "other_examples": sorted(visible - programs),
                    "missing_exclusions": sorted(proofs - erased),
                    "hidden_programs": sorted(erased - proofs),
                    "duplicates": len(reported) - len(visible),
                }
            )
        counts.update(
            programs=len(programs),
            programs_visible=len(programs & visible),
            proofs=len(proofs),
            proofs_excluded=len(proofs & erased - visible),
            comments=len(comments),
            commands_in_comments=len(comments & visible),
        )
    return {**counts, "differences": differences}


def study(directory: Path) -> dict:
    texts = {s.path: s.text for s in read_sources([str(directory)], ())}
    gold = Path(__file__).with_name("cslib_examples.json")
    labels = json.loads(gold.read_bytes())
    if len(texts) != 401 or snapshot(texts) != labels["tree_sha256"]:
        raise ValueError("Expected the original 401 CSLib 4.38.0-rc2 Lean files")
    lines = labels["lines"]
    files = (assess({k: v})["files"][0] for k, v in texts.items())
    return {
        "version": __version__,
        "snapshot": labels["snapshot"],
        "tree_sha256": labels["tree_sha256"],
        "labels_sha256": hashlib.sha256(gold.read_bytes()).hexdigest(),
        "individual": measure(files, lines),
        "project": measure(assess(texts)["files"], lines),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Root of the extracted CSLib release")
    args = parser.parse_args()
    result = study(args.source)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    for mode in ("individual", "project"):
        case = result[mode]
        if case["differences"] or (case["programs"], case["proofs"], case["comments"]) != (
            59,
            449,
            38,
        ):
            raise SystemExit(1)


if __name__ == "__main__":
    main()
