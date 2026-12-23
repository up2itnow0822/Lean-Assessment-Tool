"""Reproduce the published worksheet comparison using a local checkout as inert text."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.inputs import MAX_FILE, decode
from lean_assess.local_io import read_bytes
from lean_assess.scoring import gate

EVIDENCE = Path(__file__).resolve().parents[1] / "docs/evidence/v1.8-lab.json"


def verified_files(root: Path, hashes: dict[str, str]) -> dict[str, str]:
    result = {}
    for name, expected in hashes.items():
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or path.suffix != ".lean":
            raise ValueError("Invalid reference path")
        raw = read_bytes(root / path, MAX_FILE)
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError(
                f"Expected the recorded upstream revision and original bytes for {name}"
            )
        result[name] = decode(name, raw).text
    return result


def change_bodies(text: str, regions: list[list]) -> str:
    lines = text.splitlines(keepends=True)
    for first, last, _ in sorted(regions, reverse=True):
        example = "".join(lines[first - 1 : last])
        head, marker, body = example.rpartition(":= by")
        if not head.lstrip().startswith("example") or not marker or not body.strip():
            raise ValueError(f"Missing proof body on lines {first} to {last}")
        lines[first - 1 : last] = [head + marker + "\n  -- CLASSROOM_PROOF_CHANGE\n  exact sorry\n"]
    return "".join(lines)


def run(root: Path) -> dict:
    manifest = json.loads(EVIDENCE.read_text(encoding="utf-8"))
    files = verified_files(root, manifest["input_sha256"])
    before = assess(files)
    coverage = 0
    edited = {}
    for row in before["files"]:
        name = row["path"]
        regions = manifest["reference_ranges"].get(Path(name).stem, [])
        coverage += sum(
            any(i <= first and j >= last for i, j in row["proof_ranges"])
            for first, last, _ in regions
        )
        edited[name] = change_bodies(files[name], regions)
    after = assess(edited, baseline=before)
    changes = after["comparison"]
    return {
        "version": before["version"],
        "course_commit": manifest["commit"],
        "files": len(files),
        "selected": manifest["selected_examples"],
        "excluded": coverage,
        "identical_score": before["score"] == after["score"],
        "gate_passed": gate(after, fail_on="error")["passed"],
        "changes": {key: changes[key] for key in ("new", "retained", "resolved", "score_delta")},
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("course", type=Path, help="Root of the pinned pl-lean checkout")
    args = parser.parse_args()
    try:
        result = run(args.course)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))
    return int(
        not (
            result["excluded"] == result["selected"] == 23
            and result["files"] == 17
            and result["identical_score"]
            and result["gate_passed"]
            and not result["changes"]["new"]
            and not result["changes"]["resolved"]
        )
    )


if __name__ == "__main__":
    raise SystemExit(main())
