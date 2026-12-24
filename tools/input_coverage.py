"""Measure source argument selection against the pinned compiler's signatures.

Read the compiler inventory separately from the library texts. Insert artificial
calls in memory to exercise the source scanner. These calls are never compiled.
Coverage measures the scanner's treatment of supplied positions. It does not
measure whether Lean would accept a particular artificial term.
"""

from __future__ import annotations

import argparse
import json
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

from lean_assess import __version__
from lean_assess.inputs import read_sources
from lean_assess.model import Source
from lean_assess.proofs import project
from tools.header_study import ROOTS
from tools.library_study import reference

ORACLE = Path(__file__).with_name("SlotOracle.lean").resolve()
DEFINITION = re.compile(r"(?:^|\s)(def|abbrev)\s+$")
FORMS = ("ordinary", "direct", "wrapped", "specialized")


@dataclass
class Probe:
    form: str
    declaration: dict
    text: str
    marks: dict[int, bool]


def _start(label: str, index: int, form: str) -> str:
    name = "_root_." + label
    head = name if form == "ordinary" else "@" + name
    text = f"private def suppliedCase{index}Form{form} : Nat := "
    return text + ("(" + head if form == "wrapped" else head)


def _form(row: dict, index: int, form: str) -> Probe:
    """Determine supplied positions from compiler binders before reading scan results."""
    text = _start(row["name"], index, form)
    marks = {}
    for i, slot in enumerate(row["arguments"]):
        inferred = form == "ordinary" or (form == "wrapped" and i > 0)
        if inferred and not slot["explicit"]:
            continue
        if form == "specialized" and i == 0 and slot["typeParam"]:
            text += " Nat"
        else:
            marks[len(text) + 2] = slot["proof"]
            text += " sorry"
        if form == "wrapped" and i == 0:
            text += ")"
    return Probe(form, row, text, marks)


def _match(row: dict, line: str) -> bool:
    col = row["column"]
    label = line[col : row["endColumn"]]
    return (
        bool(DEFINITION.search(line[:col]))
        and "«" not in label
        and ("." + row["name"]).endswith("." + label.removeprefix("_root_."))
    )


def _select(rows: list[dict], source: str, counts: Counter) -> list[dict]:
    """Require an unambiguous declaration and the original written name."""
    lines = source.split("\n")
    hits = defaultdict(list)
    for row in rows:
        n = row["line"]
        if row["endLine"] != n or not 1 <= n <= len(lines):
            counts["invalid_range"] += 1
        elif _match(row, lines[n - 1]):
            hits[n, row["column"]].append(row)
        else:
            counts["other_position_or_spelling"] += 1
    selected = []
    for _, candidates in sorted(hits.items()):
        if len(candidates) == 1:
            selected.extend(candidates)
        else:
            counts["ambiguous"] += len(candidates)
    counts["selected"] += len(selected)
    return selected


def _position(probe: Probe, line: int, kept: set[tuple[int, int]], counts: Counter) -> dict:
    hidden_data = []
    visible_proofs = []
    for col, proof in probe.marks.items():
        visible = (line, col) in kept
        if proof:
            counts["proof_inputs"] += 1
            if visible:
                visible_proofs.append(col)
        else:
            counts["program_inputs"] += 1
            if not visible:
                hidden_data.append(col)
    counts["program_inputs_hidden"] += len(hidden_data)
    counts["proof_inputs_visible"] += len(visible_proofs)
    if not (hidden_data or visible_proofs):
        return {}
    return {
        "form": probe.form,
        "name": probe.declaration["name"],
        "declaration_line": probe.declaration["line"],
        "hidden_values": len(hidden_data),
        "visible_proofs": len(visible_proofs),
    }


def _visible(path: str, text: str, first: int) -> tuple[set[int], set[tuple[int, int]]]:
    program = project(Source(path, text))
    headers = {unit.header[0].line for unit in program.units if unit.header}
    kept = {
        (t.line, t.column)
        for unit in program.units
        for t in unit.tokens
        if t.line >= first and t.value == "sorry"
    }
    return headers, kept


def _compare(path: str, source: str, selected: list[dict], forms: dict) -> list[dict]:
    probes = [_form(row, i, form) for i, row in enumerate(selected) for form in FORMS]
    first = source.count("\n") + 3
    text = source + "\n\n" + "\n".join(item.text for item in probes) + "\n"
    headers, kept = _visible(path, text, first)
    gaps = []
    for line, probe in enumerate(probes, first):
        if line not in headers:
            raise ValueError(f"Missing generated {probe.form} call in {path} at line {line}")
        forms[probe.form]["calls"] += 1
        if gap := _position(probe, line, kept, forms[probe.form]):
            gaps.append({"path": path, **gap})
    return gaps


def study(sources: dict[str, str], records: list[dict]) -> dict:
    modules = defaultdict(list)
    for row in records:
        modules[row["origin"].replace(".", "/") + ".lean"].append(row)
    selection = Counter()
    counts = {form: Counter() for form in FORMS}
    gaps = []
    files = 0
    for path, rows in sorted(modules.items()):
        if path not in sources:
            selection["outside_project"] += len(rows)
            continue
        selected = _select(rows, sources[path], selection)
        if selected:
            files += 1
            gaps.extend(_compare(path, sources[path], selected, counts))
    if sum(selection.values()) != len(records):
        raise ValueError("Incomplete selection accounting")
    if any(row["calls"] != selection["selected"] for row in counts.values()):
        raise ValueError("Incomplete call accounting")
    return {
        "version": __version__,
        "reference": len(records),
        "source_files": files,
        "selection": dict(selection),
        "forms": counts,
        "gaps": gaps,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trusted-reference", type=Path, required=True)
    args = parser.parse_args()
    root = args.trusted_reference.resolve() / "src"
    sources = {s.path: s.text for s in read_sources([str(root / d) for d in ROOTS], (), root)}
    result = study(sources, reference(ORACLE))
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return int(
        any(not c["proof_inputs"] or c["program_inputs_hidden"] for c in result["forms"].values())
    )


if __name__ == "__main__":
    raise SystemExit(main())
