"""Compare COR010 to the Lean executable on small, generated, import-free programs."""

import json
import shutil
import subprocess

from lean_assess import __version__
from lean_assess.engine import assess

# Deliberately independent from the implementation's sets of accepted types.
RESULTS = (
    "Nat",
    "Int",
    "Bool",
    "String",
    "Char",
    "Unit",
    "Float",
    "Float32",
    "UInt8",
    "UInt16",
    "UInt32",
    "UInt64",
    "USize",
    "Int8",
    "Int16",
    "Int32",
    "Int64",
    "ISize",
    "Rat",
)
VALUES = ("false", "Bool.true", '"fresh"', 'r"fresh"', "'x'", "0", "1", "2", "-1", "1.5", "()")


def compare(lean: str, result: str) -> dict:
    # One result type per batch avoids truncating later diagnostics at maxErrors.
    program = "".join(f"def sampleValue{i} : {result} := {v}\n" for i, v in enumerate(VALUES))
    completed = subprocess.run(
        [lean, "--json", "--stdin"], input=program, text=True, capture_output=True, timeout=20
    )
    messages = [json.loads(line) for line in completed.stdout.splitlines()]
    errors = [m["pos"]["line"] for m in messages if m["severity"] == "error"]
    if completed.returncode != int(bool(errors)) or not all(1 <= n <= len(VALUES) for n in errors):
        raise ValueError(f"Unexpected compiler result for {result}")
    rejected = set(errors)
    report = assess({"Batch.lean": program})
    if report["summary"]["units"] != len(VALUES):
        raise ValueError(f"Missing program in {result} batch")
    warnings = [i["line"] for i in report["findings"] if i["rule"] == "COR010"]
    return {
        "type": result,
        "compiler_diagnostics": len(errors),
        "rejected": sorted(rejected),
        "source_warnings": sorted(warnings),
        "match": sorted(rejected) == sorted(warnings),
    }


def main() -> int:
    lean = shutil.which("lean")
    if not lean:
        raise ValueError("Lean is required for the literal comparison")
    version = subprocess.run(
        [lean, "--version"], text=True, capture_output=True, check=True, timeout=20
    )
    if "4.38.0-rc2" not in version.stdout:
        raise ValueError("Use the pinned Lean 4.38.0-rc2 compiler for the comparison")
    rows = [compare(lean, result) for result in RESULTS]
    total = len(RESULTS) * len(VALUES)
    rejected = sum(len(row["rejected"]) for row in rows)
    mismatches = [r["type"] for r in rows if not r["match"]]
    print(
        json.dumps(
            {
                "version": __version__,
                "compiler": version.stdout.strip(),
                "totals": {
                    "tested": total,
                    "rejected": rejected,
                    "accepted": total - rejected,
                    "diagnostics": sum(r["compiler_diagnostics"] for r in rows),
                    "warnings": sum(len(r["source_warnings"]) for r in rows),
                    "mismatching_types": mismatches,
                },
                "values_by_line": {i: v for i, v in enumerate(VALUES, 1)},
                "batches": rows,
            },
            indent=2,
        )
    )
    return int(bool(mismatches) or not 0 < rejected < total)


if __name__ == "__main__":
    raise SystemExit(main())
