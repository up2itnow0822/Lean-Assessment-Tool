"""Repeatable unbuilt-source evaluation and optional Lean reference proof checks."""

from __future__ import annotations

import argparse
import json
import time
from collections import Counter
from pathlib import Path

from lean_assess import __version__
from lean_assess.compiler import elaborate
from lean_assess.engine import assess
from lean_assess.inputs import MAX_FILE, decode
from lean_assess.local_io import read_bytes
from lean_assess.model import Source
from lean_assess.proofs import project


def review(root: Path) -> dict:
    start = time.monotonic()
    counts, rules = Counter(), Counter()
    invalid, skipped = [], []
    for f in sorted(root.rglob("*.lean")):
        path = f.relative_to(root).as_posix()
        if f.is_symlink() or not f.is_file():
            skipped.append(path)
            continue
        raw = read_bytes(f, MAX_FILE)
        counts["source_bytes"] += len(raw)
        try:
            src = decode(path, raw)
        except ValueError as e:
            if "not valid UTF-8" not in str(e):
                raise
            invalid.append(path)
            continue
        result = assess({path: src.text})
        counts.update(result["summary"])
        rules.update(d["rule"] for d in result["findings"])
    return {
        "source": root.name,
        "totals": dict(counts),
        "rules": dict(sorted(rules.items())),
        "invalid_utf8": invalid,
        "skipped_links": skipped,
        "wall_seconds": round(time.monotonic() - start, 2),
    }


def folding(path: Path, trusted: bool) -> dict:
    source = Source(path.name, path.read_text(encoding="utf-8"))
    sem = elaborate(source) if trusted else None
    program = project(source, sem)
    ranges = [(source.at(a)[0], source.at(b - 1)[0]) for a, b in program.proofs]
    text = Path(str(path) + ".out.expected").read_text(encoding="utf-8")
    _, end = json.JSONDecoder().raw_decode(text)
    entries = json.loads(text[end:])
    expected = [(r["startLine"] + 1, r["endLine"] + 1) for r in entries if r["kind"] == "proof"]
    missed = [e for e in expected if not any(a <= e[0] and b >= e[1] for a, b in ranges)]
    if missed:
        raise ValueError(f"{path.name} missed upstream proof ranges {missed}")
    return {
        "fixture": path.name,
        "mode": "trusted" if trusted else "source",
        "expected_multiline": len(expected),
        "covered": len(expected) - len(missed),
        "excluded_declarations": len(ranges),
        "program_units": len(program.units),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("roots", nargs="+", type=Path)
    parser.add_argument(
        "--trusted-reference",
        type=Path,
        help="Explicitly trust the two upstream proof folding fixtures in a Lean checkout",
    )
    args = parser.parse_args()
    report = {"version": __version__, "individual_files": [review(root) for root in args.roots]}
    if args.trusted_reference:
        base = args.trusted_reference / "tests" / "server_interactive"
        fixtures = [base / "foldingRangeProofs.lean", base / "foldingRangeProofsModule.lean"]
        report["proof_oracle"] = [
            folding(path, mode) for path in fixtures for mode in (False, True)
        ]
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
