"""Use Lean to label two-operator expressions built entirely from these fixed inputs."""

from __future__ import annotations

import hashlib
import itertools
import json
import subprocess
from collections import Counter
from dataclasses import dataclass

from lean_assess import __version__
from lean_assess.engine import assess

HEADER = """set_option linter.defProp false
set_option pp.notation false
universe u v
def Payload (α : Sort u) (β : Sort v) : Type (max u v) := PLift α × PLift β
def Preserves (α : Sort u) (β : Sort v) : Prop := Nonempty α → Nonempty β
"""
LEFT = (
    "infixl:65",
    "infixl:50",
    "infixr:50",
    "infix:50",
    "infixr:35",
    "infixr:8",
    "notation:60:61:61",
    "notation:60::",
    "notation:12:min:min",
)
RIGHT = (
    "infixl:65",
    "infixl:50",
    "infixr:50",
    "infix:50",
    "infixr:45",
    "notation:50::",
    "notation:50:51:51",
    "notation:50:50:51",
    "notation:50:51:50",
    "notation:50:max:max",
)
EXPRESSIONS = (
    "Nat ∙∙ Bool routes String",
    "Nat routes String ∙∙ Bool",
    "Nat ∙∙ String ∙∙ Nat routes Bool",
    "Nat routes String ∙∙ Nat routes Bool",
    "Nat routes String routes Nat ∙∙ Bool",
    "(Nat ∙∙ Bool) routes String",
    "Nat ∙∙ (Bool routes String)",
    "Nat routes (String ∙∙ Bool)",
    "(Nat routes String) ∙∙ Bool",
)


def _notation(word: str, target: str, spec: str) -> str:
    kind, precedence, *slots = spec.split(":")
    if not slots:
        return f'local {kind}:{precedence} " {word} " => {target}'
    x, y = (":" + level if level else "" for level in slots)
    return f'local notation:{precedence} x{x} " {word} " y{y} => {target} x y'


def questions() -> str:
    lines: list[str] = list(HEADER.splitlines())
    for a, b, swap in itertools.product(LEFT, RIGHT, (False, True)):
        x, y = ("Preserves", "Payload") if swap else ("Payload", "Preserves")
        lines.extend(("section", _notation("∙∙", x, a), _notation("routes", y, b)))
        lines.extend("#check " + expr for expr in EXPRESSIONS)
        lines.append("end")
    return "\n".join(lines) + "\n"


def _compiler(text: str, status: int) -> list[dict]:
    # Only the two original, fixed programs constructed below go to Lean.
    run = subprocess.run(
        ["lean", "--stdin", "--json", "-DmaxErrors=2000"],
        input=text,
        text=True,
        capture_output=True,
        timeout=220,
        check=False,
    )
    if run.returncode != status or run.stderr:
        raise ValueError(f"Lean exit {run.returncode}, stderr {run.stderr[:200]}")
    return [json.loads(line) for line in run.stdout.splitlines()]


def _labels(lines: list[str], messages: list[dict]) -> tuple[dict[int, bool], set[int]]:
    labels = {}
    rejected = set()
    for message in messages:
        n = message["pos"]["line"]
        if not lines[n - 1].startswith("#check "):
            raise ValueError(f"Unexpected diagnostic on line {n}")
        if message["severity"] == "error":
            rejected.add(n)
            continue
        result = message["data"].rsplit(" : ", 1)[-1]
        if n in labels or result.split(" ", 1)[0] not in {"Type", "Prop"}:
            raise ValueError(f"Unexpected Lean output on line {n}")
        labels[n] = result == "Prop"
    return labels, rejected


@dataclass
class Examples:
    text: str
    holes: set[tuple[int, int]]
    proofs: set[int]
    rejected: int


def _examples(queries: str) -> Examples:
    lines = queries.splitlines()
    labels, rejected = _labels(lines, _compiler(queries, 1))
    holes = set()
    proofs = set()
    examples = []
    for n, line in enumerate(lines, 1):
        # With a syntax error Lean may still print the type of a shorter prefix.
        if n in rejected:
            continue
        if line.startswith("#check "):
            line = "example : " + line.removeprefix("#check ") + " := sorry"
            if labels[n]:
                proofs.add(len(examples) + 1)
            else:
                holes.add((len(examples) + 1, line.index("sorry") + 1))
        examples.append(line)
    return Examples("\n".join(examples) + "\n", holes, proofs, len(rejected))


def _confirm(cases: Examples) -> None:
    """Compile every retained example again. Require exactly one admission per line."""
    counts = Counter()
    for msg in _compiler(cases.text, 0):
        if msg["severity"] != "warning" or not msg["data"].startswith("declaration uses `sorry"):
            raise ValueError(f"Unexpected diagnostic on line {msg['pos']['line']}")
        counts[msg["pos"]["line"]] += 1
    expected = cases.proofs | {n for n, _ in cases.holes}
    if counts != Counter(expected):
        raise ValueError("The admitted declaration locations changed.")


def _sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def study() -> dict:
    queries = questions()
    cases = _examples(queries)
    _confirm(cases)
    if (len(cases.proofs), len(cases.holes), cases.rejected) != (706, 706, 208):
        raise ValueError("The Lean 4.38 reference set changed.")
    result = assess({"Types.lean": cases.text})
    observed = Counter(
        (d["line"], d["column"]) for d in result["findings"] if d["rule"] == "COR001"
    )
    excluded = result["files"][0]["proof_ranges"]
    if observed != Counter(cases.holes):
        raise ValueError("The missing data locations disagree with Lean.")
    if Counter(tuple(p) for p in excluded) != Counter((n, n) for n in cases.proofs):
        raise ValueError("The excluded declarations disagree with Lean.")
    return {
        "version": __version__,
        "query_sha256": _sha(queries),
        "accepted_sha256": _sha(cases.text),
        "rejected_by_lean": cases.rejected,
        "data": len(cases.holes),
        "proof": len(cases.proofs),
        "mismatches": 0,
    }


if __name__ == "__main__":
    print(json.dumps(study(), indent=2))
