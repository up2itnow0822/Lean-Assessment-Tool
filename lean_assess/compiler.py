"""Opt-in Lean elaboration for trusted projects. This is not an execution sandbox."""

from __future__ import annotations

import json
import os
import shutil
import signal
import subprocess
import tempfile
import time
from contextlib import suppress
from pathlib import Path

from .model import Semantic, Source, merge_spans
from .operations import IDENTITIES

BRIDGE = Path(__file__).with_name("Bridge.lean").resolve()
PREFIX = "LEAN_ASSESS_JSON "


def _offsets(source: Source, spans: list[dict]) -> dict[int, int]:
    # Convert the small set of reported UTF-8 offsets in one linear pass.
    points = sorted({s[k] for s in spans for k in ("start", "stop")})
    encoded = source.text.encode("utf-8")
    offsets = {}
    pos = index = 0
    for point in points:
        if not 0 <= point <= len(encoded):
            raise ValueError("Out-of-range Lean source span")
        index += len(encoded[pos:point].decode("utf-8"))
        offsets[point] = index
        pos = point
    return offsets


def _span(result: Semantic, kind: str, start: int, end: int) -> None:
    match kind:
        case "term" | "incompleteProof":
            result.terms.append((start, end))
            if kind == "incompleteProof":
                result.incomplete_proof_ends.add(end)
        case "valueHole":
            result.value_holes.add(start)
        case "programHole":
            result.program_holes.add(start)
        case "guard" | "incompleteGuard":
            result.guards[start] = end
            if kind == "incompleteGuard":
                result.incomplete_guards.add(start)
        case "skippedAction":
            result.skipped_actions.append((start, end))
        case "dataTactic":
            result.data_tactics.add(start)
        case "program" | "proof":
            result.declarations.append((start, kind == "proof"))
        case _:
            _binding(result, kind, start, end)


def _binding(result: Semantic, kind: str, start: int, end: int) -> None:
    """Read binder-level facts, keyed by the declaration of the local name."""
    match kind:
        case "recursiveProof" | "recursiveData" | "unresolvedRecursion":
            result.recursive_bindings[start] = (end, kind == "recursiveProof")
            if kind == "unresolvedRecursion":
                result.unresolved_recursions.add(start)
        case "unusedDataBinder":
            result.unused_data_binders.add(start)
        case "proofDefault" | "dataDefault":
            result.proof_defaults[start] = kind == "proofDefault"


def _reference(result: Semantic, name: str, start: int, end: int) -> None:
    # Nested term info can describe one token more than once.
    # A confirmed constant takes precedence over a local marker.
    if name in IDENTITIES:
        result.references[start, end] = name
    elif not name:
        result.references.setdefault((start, end), "")


def decode(source: Source, obj: dict) -> Semantic:
    if obj["headerFailed"]:
        detail = next((m["data"] for m in obj["messages"] if m["severity"] == "error"), "")
        raise ValueError(f"{source.path}: Lean could not load the module header. {detail[:300]}")
    result = Semantic(obj["lean"], messages=obj["messages"], missing=obj["missing"])
    offsets = _offsets(source, obj["spans"])
    for span in obj["spans"]:
        start, end = offsets[span["start"]], offsets[span["stop"]]
        kind = span["kind"]
        if kind.startswith("fileReference:"):
            key = (start, end)
            name = kind.removeprefix("fileReference:")
            if result.file_references.setdefault(key, name) != name:
                result.file_references[key] = ""  # Conflicting recovery trees are ambiguous.
        elif kind.startswith("reference:"):
            _reference(result, kind.removeprefix("reference:"), start, end)
        else:
            _span(result, kind, start, end)
    result.declarations.sort()
    result.terms = merge_spans(result.terms)
    result.skipped_actions = merge_spans(result.skipped_actions)
    return result


def _stop(proc: subprocess.Popen) -> None:
    if os.name == "posix":
        with suppress(ProcessLookupError):
            os.killpg(proc.pid, signal.SIGKILL)
    else:
        proc.kill()
    proc.wait()


def _run(
    command: list[str], input_text: str, timeout: float, *, limit: int = 32 * 1024 * 1024
) -> tuple[int, str]:
    """Bound response memory, include child Lake processes in POSIX timeouts."""
    with tempfile.TemporaryFile() as src, tempfile.TemporaryFile() as output:
        src.write(input_text.encode("utf-8"))
        src.seek(0)
        deadline = time.monotonic() + timeout
        with subprocess.Popen(
            command,
            stdin=src,
            stdout=output,
            stderr=subprocess.STDOUT,
            start_new_session=os.name == "posix",
            shell=False,
        ) as proc:
            try:
                while proc.poll() is None:
                    if os.fstat(output.fileno()).st_size > limit:
                        raise ValueError("Trusted Lean exceeded the output limit")
                    left = deadline - time.monotonic()
                    if left <= 0:
                        raise ValueError(f"Trusted Lean timed out after {timeout}s")
                    with suppress(subprocess.TimeoutExpired):
                        proc.wait(timeout=min(left, 0.05))
            except BaseException:
                _stop(proc)
                raise
            output.seek(0)
            data = output.read(limit + 1)
            if len(data) > limit:
                raise ValueError("Trusted Lean exceeded the output limit")
            return proc.returncode, data.decode("utf-8", errors="replace")


def elaborate(source: Source, *, lake: bool = False, timeout: int = 90) -> Semantic:
    """Used only by an explicit CLI switch, never by config or the HTTP API."""
    tool = "lake" if lake else "lean"
    executable = shutil.which(tool)
    if not executable:
        raise ValueError(f"Trusted analysis requires {tool} on PATH (Lean 4.38.0-rc2).")
    prefix = [executable, "env", "lean"] if lake else [executable]
    module = ".".join(Path(source.path).with_suffix("").parts).strip(".")
    command = [*prefix, "--run", str(BRIDGE), source.path, module or "Input", *sorted(IDENTITIES)]
    try:
        status, response = _run(command, source.text, timeout)
    except ValueError as exc:
        raise ValueError(f"{source.path}: {exc}") from exc
    record = next((s for s in reversed(response.split("\n")) if s.startswith(PREFIX)), None)
    if status or not record:
        detail = response.strip()[:350]
        raise ValueError(f"{source.path}: Lean bridge failed. Use Lean 4.38.0-rc2. {detail}")
    try:
        return decode(source, json.loads(record[len(PREFIX) :]))
    except (KeyError, TypeError, json.JSONDecodeError) as exc:
        raise ValueError("Malformed response from Lean bridge") from exc
