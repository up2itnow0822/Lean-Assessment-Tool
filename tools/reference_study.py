"""Compare direct program links with existing Lean editor indexes. No compilation."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from lean_assess import __version__
from lean_assess.engine import assess
from lean_assess.inputs import MAX_FILE, decode
from lean_assess.local_io import check_path, read_bytes

# Version 6 of Ilean is specified in Lean/Server/References.lean and
# Lean/Data/Lsp/Internal.lean. Source spans in this file format use UTF-16.
MAX_INDEX = 8 * 1024 * 1024
Pair = tuple[str, str]
Range = tuple[int, int, int, int]


@dataclass
class Index:
    lines: dict[str, int]
    uses: list[tuple[Pair, Range]]


def _name(text: str, module: str = "") -> str:
    prefix = "_private." + module + "."
    if module and text.startswith(prefix):
        text = text[len(prefix) :].split(".", 1)[-1]
    return re.sub("«([^«».]+)»", r"\1", text)


def _definitions(data: dict) -> dict[str, int]:
    lines = {}
    for raw, pos in data["decls"].items():
        key = _name(raw, data["module"])
        # Selection start is distinct from the beginning of an attribute or docstring.
        lines[key] = pos[4] if key not in lines else None
    return {k: v for k, v in lines.items() if v is not None}


def read_index(data: dict) -> Index:
    refs = data["references"]
    if data["version"] != 6 or not isinstance(refs, list) or len(refs) % 2:
        raise ValueError("Expected complete Lean editor data in Ilean format 6")
    module = data["module"]
    lines = _definitions(data)
    uses = []
    for key, info in zip(refs[::2], refs[1::2], strict=True):
        if key[:2] != [0, module]:
            continue
        target = _name(key[2], module)
        if target not in lines:
            continue
        for point in info["usages"]:
            if len(point) != 5:
                continue
            name = _name(point[4], module)
            if name != target and name in lines:
                uses.append(((name, target), tuple(point[:4])))
    return Index(lines, uses)


def coordinates(lines: list[str], line: int, column: int) -> tuple[int, int]:
    raw = lines[line].encode("utf-16-le")[: 2 * column]
    return line + 1, len(raw.decode("utf-16-le")) + 1


def _inside(u: dict, line: int) -> bool:
    return u["line"] - 1 <= line < u["end_line"]


def _overlap(text: list[str], span: Range, hidden: list[list[int]]) -> bool:
    if not hidden:
        return False
    a, b, c, d = span
    first = coordinates(text, a, b)
    end = coordinates(text, c, d)
    return any(min((y, z), end) > max((w, x), first) for w, x, y, z in hidden)


def _eligible(file: dict, index: Index) -> dict[str, dict]:
    counts = Counter(_name(u["name"]) for u in file["declarations"])
    rows = {}
    for u in file["declarations"]:
        name = _name(u["name"])
        if counts[name] == 1 and name in index.lines and _inside(u, index.lines[name]):
            rows[name] = u
    return rows


def compare(text: str, file: dict, index: Index) -> Counter[str]:
    rows = _eligible(file, index)
    callers = {k for k, u in rows.items() if u["kind"] in {"def", "abbrev", "opaque"}}
    reported = {(x, _name(y)) for x in callers for y in rows[x]["references"] if _name(y) in rows}
    indexed: set[Pair] = set()
    excluded = 0
    lines = text.split("\n")
    for pair, span in index.uses:
        x, y = pair
        if x not in callers or y not in rows:
            continue
        if not (_inside(rows[x], span[0]) and _inside(rows[x], span[2])):
            continue
        if _overlap(lines, span, file["embedded_ranges"]):
            excluded += 1
            continue
        indexed.add(pair)
    return Counter(
        files=1,
        eligible_sources=len(callers),
        eligible_targets=len(rows),
        files_with_links=int(bool(indexed)),
        excluded_proof_mentions=excluded,
        indexed=len(indexed),
        reported=len(reported),
        matched=len(indexed & reported),
    )


def _inputs(toolchain: Path, source: Path) -> Iterator[tuple[str, bytes, bytes]]:
    library = toolchain / "lib/lean"
    check_path(library)
    for path in sorted(library.rglob("*.ilean")):
        name = path.relative_to(library).with_suffix(".lean")
        if name.parts[0] in {"Lake", "Lake.lean", "LakeMain.lean"}:
            name = Path("lake") / name
        raw = read_bytes(source / name, MAX_FILE)
        if raw != read_bytes(toolchain / "src/lean" / name, MAX_FILE):
            raise ValueError(f"Toolchain sources differ for {name}")
        yield "src/" + name.as_posix(), raw, read_bytes(path, MAX_INDEX)


def study(toolchain: Path, source: Path) -> dict:
    totals = Counter()
    groups = {"diagnostic": Counter(), "validation": Counter()}
    inputs = hashlib.sha256()
    for path, raw, encoded in _inputs(toolchain, source):
        group = int(hashlib.sha256(path.encode()).hexdigest()[:6], 16) % 5
        inputs.update(hashlib.sha256(path.encode()).digest())
        inputs.update(hashlib.sha256(raw).digest())
        inputs.update(hashlib.sha256(encoded).digest())
        reference = read_index(json.loads(encoded))
        code = decode(path, raw).text
        file = assess({path: code})["files"][0]
        values = compare(code, file, reference)
        totals.update(values)
        groups["diagnostic" if group else "validation"].update(values)
    if not totals["indexed"]:
        raise ValueError("No comparable same-file references")
    return {"version": __version__, "inputs_sha256": inputs.hexdigest(), "totals": totals, **groups}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", type=Path, required=True, help="Unpacked Lean release")
    parser.add_argument(
        "--source", type=Path, required=True, help="Matching Lean source tree (src)"
    )
    args = parser.parse_args()
    print(json.dumps(study(args.toolchain, args.source), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
