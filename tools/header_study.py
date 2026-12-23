"""Compare source imports and direct program edges with two Lean header parsers."""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.inputs import read_sources

ORACLE = Path(__file__).with_name("HeaderOracle.lean").resolve()
ROOTS = ("Init", "Std", "Lean", "Init.lean", "Std.lean", "Lean.lean")


def reference(root: Path, paths: list[str]) -> tuple[dict[str, list[dict]], list[str]]:
    """Use only with the pinned, trusted Lean toolchain and checkout."""
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("The comparison requires Lean 4.38.0-rc2")
    rows = {}
    differences = []
    for offset in range(0, len(paths), 200):
        batch = paths[offset : offset + 200]
        output = subprocess.run(
            [lean, "--run", str(ORACLE), *batch],
            cwd=root,
            check=True,
            text=True,
            encoding="utf-8",
            stdout=subprocess.PIPE,
            timeout=90,
        )
        for path, line in zip(batch, output.stdout.splitlines(), strict=True):
            row = json.loads(line)
            if row["path"] != path:
                raise ValueError(f"Unexpected source file in reference for {path}")
            rows[path] = row["imports"]
            if not row["fastMatches"]:
                differences.append(path)
    return rows, differences


def _targets(imports: list[dict], programs: set[str]) -> set[str]:
    # These pinned official inputs use simple, unquoted module components.
    if any("«" in i["name"] for i in imports):
        raise ValueError("Review the reference mapping for quoted modules")
    candidates = {i["name"].replace(".", "/") + ".lean" for i in imports}
    return candidates & programs


def compare(report: dict, expected: dict) -> dict:
    files = {f["path"]: f for f in report["files"]}
    if files.keys() != expected.keys():
        raise ValueError("The report and the reference cover different inputs")
    programs = {k for k, f in files.items() if f["units"]}
    headers = []
    graphs = []
    edges = 0
    for path, imports in expected.items():
        if files[path]["imports"] != imports:
            headers.append(path)
        targets = _targets(imports, programs) if path in programs else set()
        edges += len(targets)
        if sorted(targets) != files[path]["local_imports"]:
            graphs.append(path)
    return {
        "version": report["version"],
        "files": len(files),
        "program_files": len(programs),
        "expected_imports": sum(len(imp) for imp in expected.values()),
        "observed_imports": sum(len(f["imports"]) for f in files.values()),
        "expected_edges": edges,
        "observed_edges": report["modules"]["local_edges"],
        "header_differences": headers,
        "graph_differences": graphs,
    }


def study(root: Path) -> dict:
    src = root.resolve() / "src"
    sources = {s.path: s.text for s in read_sources([str(src / d) for d in ROOTS], (), src)}
    expected, differences = reference(src, sorted(sources))
    return {**compare(assess(sources), expected), "fast_parser_differences": differences}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--trusted-reference", required=True, type=Path, help="Lean v4.38.0-rc2 source root"
    )
    result = study(parser.parse_args().trusted_reference)
    print(json.dumps(result, indent=2))
    return int(bool(result["header_differences"] or result["graph_differences"]))


if __name__ == "__main__":
    raise SystemExit(main())
