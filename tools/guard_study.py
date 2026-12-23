"""Compare #guard positions to Lean's standard parser without loading project imports."""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
from collections.abc import Iterator
from pathlib import Path

from lean_assess import __version__
from lean_assess.model import Source
from lean_assess.proofs import project

ORACLE = Path(__file__).with_name("GuardOracle.lean").resolve()


def _reference(paths: list[Path]) -> Iterator[dict]:
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("The comparison requires Lean 4.38.0-rc2")
    for offset in range(0, len(paths), 200):
        batch = paths[offset : offset + 200]
        output = subprocess.run(
            [lean, "--run", str(ORACLE), *(str(p.absolute()) for p in batch)],
            check=True,
            encoding="utf-8",
            stdout=subprocess.PIPE,
            timeout=120,
        )
        for path, line in zip(batch, output.stdout.splitlines(), strict=True):
            row = json.loads(line)
            if row["path"] != str(path.absolute()):
                raise ValueError(f"Unexpected file in reference for {path}")
            yield row


def study(paths: list[Path]) -> dict:
    """Keep any parser recovery separate from the position comparison."""
    differences = {}
    verified = {}
    recovery = []
    for path, oracle in zip(paths, _reference(paths), strict=True):
        if oracle["parseErrors"]:
            recovery.append(str(path))
            continue
        source = Source(str(path), path.read_text(encoding="utf-8"))
        located = project(source).guards
        actual = [[g.keyword.line, g.keyword.column] for g in located]
        if actual == oracle["checks"]:
            verified[str(path)] = len(actual)
        else:
            differences[str(path)] = {"expected": oracle["checks"], "observed": actual}
    return {
        "version": __version__,
        "selected": len(paths),
        "parse_errors": recovery,
        "matching_files": len(verified),
        "matched_checks": sum(verified.values()),
        "matched_by_path": verified,
        "differences": differences,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path, help="Pinned Lean files or source trees")
    args = parser.parse_args()
    paths = set()
    for target in args.paths:
        for file in target.rglob("*.lean") if target.is_dir() else [target]:
            if not file.is_symlink() and file.is_file() and b"#guard" in file.read_bytes():
                paths.add(file)
    if not paths:
        parser.error("No files mentioning #guard in the selected inputs")
    result = study(sorted(paths))
    print(json.dumps(result, indent=2, ensure_ascii=False))
    return int(bool(result["differences"]))


if __name__ == "__main__":
    raise SystemExit(main())
