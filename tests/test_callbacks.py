"""The declared domains of direct callbacks identify ordinary proof arguments."""

import itertools
import shutil
import unittest

from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_recursive_blocks import source
from tests.test_recursive_groups import holes, tokens

CONTROLS = """/-- Apply a reader. -/
def consume (f : True → Nat) (n : Nat) := f trivial + n
/-- Call via a function. -/
def passed (f : True → Nat) : Nat := consume f sorry
/-- Shadow with a data function. -/
def localCall (f : True → Nat) : Nat :=
  let g := f trivial
  let f := Nat.succ
  g + (f sorry)
/-- Resume calling the outer parameter. -/
def restore (f : True → Nat) : Nat :=
  let n := (fun (f : Nat → Nat) => f sorry) Nat.succ
  f sorry + n
/-- Reuse the outer name after an inner proof callback. -/
def reverseNames (f : Nat → Nat) : Nat :=
  let n := (fun (f : True → Nat) => f sorry) (fun _ => 1)
  f sorry + n
/-- Pass a named callback. -/
def named (f : True → Nat) : Nat := consume (f := f) sorry
/-- A domain with an implicit argument. -/
def defaultArgs (f : {n : Nat} → True → Nat → Nat) : Nat :=
  f (n := 2) trivial sorry
/-- A data producing tactic inside the reversal. -/
def tactic (f : Nat → Nat) : Nat :=
  let g := fun (f : True → Nat) => by exact (f sorry)
  g (fun _ => 1) + f sorry
/-- Parameterized local. -/
def again (f : True → Nat) : Nat :=
  let h (f : Nat → Nat) := f sorry
  h Nat.succ + (f sorry)
/-- Unwrap the data part in a branch. -/
def branch (f : True → Nat) (g : Option (Nat → Nat)) : Nat :=
  match g with
  | some f => f sorry
  | none => f sorry
/-- An expression returning data built with a tactic. -/
def tactics (f : Nat → True → Nat) : Nat := f (by exact sorry) (by exact sorry)
/-- Tactics as the only data argument. -/
def valueTactic (f : Nat → Nat) : Nat := f (by exact sorry)
/-- Arbitrary data should stay visible in a multiline application. -/
def multiPassed (f : True → Nat) : Nat :=
  consume
    f sorry
/-- Reuse a callback after a multiline local definition. -/
def resumed (f : True → Nat) : Nat :=
  let n :=
    1 + 3
  f sorry + n
/-- Name collision in another application across lines. -/
def staged (f : True → Nat) : Nat :=
  let g := Nat.succ
  consume
    f (g sorry)
"""

EXPECTED = [
    (4, "passed"),
    (9, "localCall"),
    (12, "restore"),
    (17, "reverseNames"),
    (19, "named"),
    (22, "defaultArgs"),
    (26, "tactic"),
    (29, "again"),
    (34, "branch"),
    (37, "tactics"),
    (39, "valueTactic"),
    (43, "multiPassed"),
    (53, "staged"),
]

LOCAL = """/-- Keep a certified amount. -/
def keep (n : Nat) (_p : True) : Nat := n
/-- Pass a proof after the nested parameter goes out of scope. -/
def nestedValue (op : Nat → Nat) : Nat :=
  let evidence : Nat → True := fun _ => by skip; exact sorry
  let applyOp := fun (evidence : Nat → Nat) => (evidence sorry)
  keep (applyOp op) (evidence 1)
/-- Shadow a local proof with a real computation. -/
def later (op : Nat → Nat) : Nat :=
  have evidence : True := trivial
  let n := keep 1 evidence
  let evidence := op
  n + (evidence sorry)
"""

RENAME = (
    LOCAL.replace("let evidence : ", "let changed : ")
    .replace("have evidence :", "have changed :")
    .replace("(evidence 1)", "(changed 1)")
    .replace("keep 1 evidence", "keep 1 changed")
)


def matrix(proof: str, value: str) -> tuple[str, list[tuple[int, int]]]:
    """Build all two-way choices for the first four argument positions."""
    lines, expected = [], []
    masks = (itertools.product("DP", repeat=size) for size in range(1, 5))
    for mask in itertools.chain.from_iterable(masks):
        typ = " → ".join([*("True" if k == "P" else "Nat" for k in mask), "Nat"])
        label = "".join(mask)
        lines += ["/-- Compute an amount. -/", f"def check{label} (op : {typ}) : Nat :="]
        for line, closing in [
            ("  let d := op", ""),
            (f"  let f := fun (k : {typ}) => by skip; exact (k", ")"),
            (f"  let g (k : {typ}) : Nat := k", ""),
        ]:
            for kind in mask:
                if kind == "D" and value == "sorry":
                    expected.append((len(lines) + 1, len(line) + 2))
                line += " " + (value if kind == "D" else proof)
            lines.append(line + closing)
        lines.append("  d + f op + g op")
    return "\n".join(lines) + "\n", expected


def positions(report):
    return [(t["line"], t["column"]) for t in report["findings"] if t["rule"] == "COR001"]


class CallbackTests(unittest.TestCase):
    def check_matrix(self, read):
        code, expected = matrix("sorry", "sorry")
        before = read(code)
        self.assertEqual(len(expected), 147)
        self.assertEqual(positions(before), expected)
        self.assertEqual(before["summary"]["units"], 30)
        code, revised = matrix("trivial", "sorry")
        after = read(code, before)
        self.assertEqual(positions(after), revised)
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(after["comparison"]["retained"], len(before["findings"]))
        self.assertTrue(gate(after, fail_on="error")["passed"])
        code, _ = matrix("sorry", "1")
        repaired = read(code)
        self.assertFalse(positions(repaired))
        self.assertTrue(gate(repaired, fail_on="error")["passed"])

    def check_controls(self, read):
        controls = read(CONTROLS)
        self.assertEqual(holes(controls), EXPECTED)
        self.assertFalse(any(t["rule"] == "COR006" for t in controls["findings"]))
        original = read(LOCAL)
        self.assertEqual(holes(original), [(6, "nestedValue"), (13, "later")])
        updated = read(RENAME, original)
        self.assertEqual(updated["comparison"]["retained"], len(original["findings"]))
        self.assertEqual(updated["score"], original["score"])
        self.assertFalse(any(t["rule"] == "COR006" for t in updated["findings"]))

    def test_source(self):
        self.check_controls(source)
        self.assertEqual(tokens(LOCAL), tokens(RENAME))
        self.check_matrix(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_controls(evaluate)
        self.check_matrix(evaluate)
