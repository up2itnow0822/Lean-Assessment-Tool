"""Compare offline classification to real Lean declaration metadata on a trusted checkout."""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path

from lean_assess import __version__
from lean_assess.compiler import elaborate
from lean_assess.inputs import MAX_FILE, decode, read_sources
from lean_assess.local_io import read_bytes
from lean_assess.model import Program, contains, merge_spans
from lean_assess.proofs import project, project_sources
from tools.header_study import ROOTS

LIBRARY = (
    "Init/Data/List/Count.lean",
    "Init/Data/List/FinRange.lean",
    "Init/Data/List/MinMax.lean",
    "Init/Data/List/Erase.lean",
    "Init/Data/List/Find.lean",
    "Std/Data/TreeMap/Basic.lean",
    "Std/Data/HashMap/Basic.lean",
)


EXTENDED = (
    "Init/Data/Option/Basic.lean",
    "Init/Data/Fin/Basic.lean",
    "Init/Data/Subtype/Basic.lean",
    "Init/Data/Array/Basic.lean",
    "Std/Net/Addr.lean",
    "Std/Time/Date/Basic.lean",
    "Init/Data/ByteArray/Basic.lean",
    "Init/Data/Vector/Basic.lean",
    "Init/Data/UInt/Basic.lean",
    "Init/Control/Option.lean",
)


RELATIONS = (
    "Init/Data/Iterators/Internal/LawfulMonadLiftFunction.lean",
    "Init/Data/Order/Factories.lean",
    "Init/Data/Order/FactoriesExtra.lean",
    "Init/Data/Order/Lemmas.lean",
    "Init/Data/Order/LemmasExtra.lean",
    "Init/Data/Order/Opposite.lean",
    "Init/Data/Order/Ord.lean",
    "Lean/Meta/TransparencyMode.lean",
    "Std/Internal/Order/Basic.lean",
)


RECORDS = (
    "Init/Data/Iterators/Basic.lean",
    "Init/Data/Order/Classes.lean",
    "Init/Data/Order/ClassesExtra.lean",
    "Init/Data/Range/Polymorphic/UpwardEnumerable.lean",
    "Init/Data/String/Lemmas/Pattern/Basic.lean",
    "Init/Grind/Module/Basic.lean",
    "Init/Grind/Ordered/Module.lean",
    "Init/Grind/Ring/Basic.lean",
    "Std/Internal/Sat/AIG/LawfulOperator.lean",
    "Std/Internal/Sat/AIG/LawfulVecOperator.lean",
)


def compare_one(root: Path, label: str) -> dict:
    src = decode(label, read_bytes(root / "src" / label, MAX_FILE))
    return compare_program(project(src))


def compare_program(source: Program) -> dict:
    src = source.source
    lean = elaborate(src)
    code = merge_spans([(unit.tokens[0].start, unit.tokens[-1].end) for unit in source.units])
    counts = Counter()
    mismatches = []
    for point, proof in sorted(set(lean.declarations)):
        covered = contains(source.proofs, point) if proof else contains(code, point)
        counts["proofs" if proof else "programs"] += 1
        if not covered:
            mismatches.append(
                {"line": src.at(point)[0], "expected": "proof" if proof else "program"}
            )
    return {
        "module": src.path,
        "lean": lean.version,
        "compiler_errors": sum(m["severity"] == "error" for m in lean.messages),
        "failed_metadata": lean.missing,
        "proofs": counts["proofs"],
        "programs": counts["programs"],
        "mismatches": mismatches,
    }


def compare_project(root: Path) -> list[dict]:
    """Keep all module context while checking the predefined cross-file sample."""
    src = root.resolve() / "src"
    manifest = Path(__file__).with_name("typed-project.txt")
    selected = set(manifest.read_text(encoding="utf-8").splitlines())
    sources = read_sources([str(src / d) for d in ROOTS], (), src)
    rows = {}
    for program in project_sources(sources):
        if program.source.path in selected:
            rows[program.source.path] = compare_program(program)
    if selected != rows.keys():
        raise ValueError(f"Missing project modules: {sorted(selected - rows.keys())}")
    return [rows[k] for k in sorted(rows)]


def arguments() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--trusted-reference",
        required=True,
        type=Path,
        help="Lean v4.38.0-rc2 checkout. Elaboration may execute code.",
    )
    parser.add_argument(
        "--extended", action="store_true", help="Include ten further program-heavy modules"
    )
    parser.add_argument(
        "--relations",
        action="store_true",
        help="Include nine modules containing law records, order instances and Boolean methods",
    )
    parser.add_argument(
        "--records",
        action="store_true",
        help="Include ten modules containing mixed records and quantified law fields",
    )
    parser.add_argument(
        "--project",
        action="store_true",
        help="Check the selected import regressions in the context of Init, Std and Lean",
    )
    args = parser.parse_args()
    if args.project and (args.extended or args.relations or args.records):
        parser.error("Use --project separately from the individual-file suites")
    return args


def sample(args: argparse.Namespace) -> list[dict]:
    labels = LIBRARY + EXTENDED if args.extended else LIBRARY
    if args.relations:
        labels += RELATIONS
    if args.records:
        labels += RECORDS
    return (
        compare_project(args.trusted_reference)
        if args.project
        else [compare_one(args.trusted_reference, label) for label in labels]
    )


def main() -> int:
    rows = sample(arguments())
    totals = {
        key: sum(row[key] for row in rows)
        for key in ("programs", "proofs", "compiler_errors", "failed_metadata")
    }
    totals["mismatches"] = sum(len(row["mismatches"]) for row in rows)
    print(json.dumps({"version": __version__, "totals": totals, "modules": rows}, indent=2))
    failed = totals["mismatches"] or totals["compiler_errors"] or totals["failed_metadata"]
    return int(bool(failed or not totals["proofs"] or not totals["programs"]))


if __name__ == "__main__":
    raise SystemExit(main())
