"""Print one reproducible program or the independent answer key for its #guard checks."""

from __future__ import annotations

import argparse
import json
from itertools import product

REVISIONS = ("original", "proof-only", "regression", "bad-proof", "repair")

SOURCE = """namespace Readings

/-- Return the final reading when there is one. -/
def latest {α : Type} (values : List α) : Option α :=
  values.getLast?

/-- Return the first reading that crossed the threshold. -/
def alert (values : List Nat) (threshold : Nat) : Option Nat :=
  values.find? (fun n => n > threshold)

/-- Collect up to a given number of readings. -/
def window {α : Type} (count : Nat) (values : List α) : List α :=
  match count, values with
  | 0, _ => []
  | _, [] => []
  | k + 1, head :: tail => head :: window k tail

/-- Pair readings with nearby readings from the second sensor. -/
def align {α β : Type} (left : List α) (right : List β) : List (α × β) :=
  List.zip left right

/-- Change the order of a pair for the receiving station. -/
def invert {α β : Type} (pair : α × β) : β × α :=
  (pair.2, pair.1)

/-- Measurement with a certificate stored alongside the data. -/
def bound : Fin 5 := ⟨3, by decide⟩

theorem sample : bound.val = 3 := by rfl

"""


def _option(x: int | None) -> str:
    return "none" if x is None else f"some {x}"


def _program(name: str) -> str:
    text = SOURCE
    if name in {"regression", "bad-proof"}:
        text = text.replace("values.getLast?", "values.head?").replace(
            "n > threshold", "n ≥ threshold"
        )
    if name in {"proof-only", "bad-proof", "repair"}:
        text = text.replace("by decide", "by have readingProof921 : True := trivial; exact sorry")
        text = text.replace("by rfl", "by sorry")
    return text


def _threshold(values: list[int], limit: int) -> tuple[int | None, bool]:
    expected = next((v for v in values if v > limit), None)
    changed = next((v for v in values if v >= limit), None)
    return expected, expected == changed


def exercise(name: str) -> tuple[str, dict[int, bool]]:
    """Build the same 131 checks for each revision and predict failures before running Lean."""
    if name not in REVISIONS:
        raise ValueError("Unknown exercise revision")
    regression = name in {"regression", "bad-proof"}
    lines = _program(name).splitlines()
    answers = {}

    def check(expression: str, expected: bool = True) -> None:
        lines.append("#guard " + expression)
        answers[len(lines)] = expected

    check("bound.val == 3")
    samples = [list(seq) for n in range(3) for seq in product([0, 1, 4], repeat=n)]
    for i, xs in enumerate(samples):
        values = f"({xs} : List Nat)"
        last = xs[-1] if xs else None
        first = xs[0] if xs else None
        check(f"latest {values} == {_option(last)}", not regression or last == first)
        for limit in (0, 1, 4):
            found, unchanged = _threshold(xs, limit)
            check(f"alert {values} {limit} == {_option(found)}", not regression or unchanged)
        for count in (0, 1, 2, 4):
            check(f"window {count} {values} == {xs[:count]}")
        ys = [2, 6, 8][: i % 4]
        pairs = list(zip(xs, ys, strict=False))
        check(f"align {values} ({ys} : List Nat) == {pairs}")
        check(f"invert ({i}, {i + 1}) == ({i + 1}, {i})")
    lines.extend(["", "end Readings"])
    return "\n".join(lines) + "\n", answers


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", choices=REVISIONS)
    parser.add_argument(
        "--answers", action="store_true", help="Print each line and expected result as JSON"
    )
    args = parser.parse_args()
    source, answers = exercise(args.revision)
    print(json.dumps(answers) if args.answers else source, end="\n" if args.answers else "")


if __name__ == "__main__":
    main()
