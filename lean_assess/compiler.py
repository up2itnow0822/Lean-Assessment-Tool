"""Opt-in Lean elaboration for trusted projects. This is not an execution sandbox."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

from .model import Semantic, Source, merge_spans

BRIDGE = Path(__file__).with_name("Bridge.lean").resolve()
PREFIX = "LEAN_ASSESS_JSON "


def decode(source: Source, obj: dict) -> Semantic:
    if obj["headerFailed"]:
        detail = next((m["data"] for m in obj["messages"] if m["severity"] == "error"), "")
        raise ValueError(f"{source.path}: Lean could not load the module header. {detail[:300]}")
    result = Semantic(obj["lean"], messages=obj["messages"], missing=obj["missing"])
    # Convert the small set of reported UTF-8 offsets in one linear pass.
    points = sorted({s[k] for s in obj["spans"] for k in ("start", "stop")})
    encoded = source.text.encode("utf-8")
    offsets = {}
    pos = index = 0
    for point in points:
        if not 0 <= point <= len(encoded):
            raise ValueError("Out-of-range Lean source span")
        index += len(encoded[pos:point].decode("utf-8"))
        offsets[point] = index
        pos = point
    for span in obj["spans"]:
        start, end = offsets[span["start"]], offsets[span["stop"]]
        match span["kind"]:
            case "term":
                result.terms.append((start, end))
            case "dataTactic":
                result.data_tactics.add(start)
            case "program" | "proof":
                result.declarations.append((start, span["kind"] == "proof"))
    result.declarations.sort()
    result.terms = merge_spans(result.terms)
    return result


def elaborate(source: Source, *, lake: bool = False, timeout: int = 90) -> Semantic:
    """Used only by an explicit CLI switch, never by config or the HTTP API."""
    tool = "lake" if lake else "lean"
    executable = shutil.which(tool)
    if not executable:
        raise ValueError(f"Trusted analysis requires {tool} on PATH (Lean 4.38.0-rc2).")
    prefix = [executable, "env", "lean"] if lake else [executable]
    module = ".".join(Path(source.path).with_suffix("").parts).strip(".")
    command = [*prefix, "--run", str(BRIDGE), source.path, module or "Input"]
    try:
        run = subprocess.run(
            command,
            input=source.text,
            text=True,
            encoding="utf-8",
            errors="replace",
            capture_output=True,
            timeout=timeout,
            check=False,
            shell=False,
        )
    except subprocess.TimeoutExpired as exc:
        raise ValueError(f"{source.path}: trusted Lean timed out after {timeout}s") from exc
    record = next((s for s in reversed(run.stdout.splitlines()) if s.startswith(PREFIX)), None)
    if run.returncode or not record:
        detail = (run.stderr or run.stdout).strip()[:350]
        raise ValueError(f"{source.path}: Lean bridge failed. Use Lean 4.38.0-rc2. {detail}")
    try:
        return decode(source, json.loads(record[len(PREFIX) :]))
    except (KeyError, TypeError, json.JSONDecodeError) as exc:
        raise ValueError("Malformed response from Lean bridge") from exc
