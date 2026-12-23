"""Compare the same program with and without a proof/data name collision."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_recursive_groups import holes, tokens

HEADER = """/-- Retain a certified value. -/
def hold (n : Nat) (_p : True) : Nat := n
"""

# @proof is the local certificate. A callback or a loop variable uses
# the same spelling in the first program and a distinct one in the second.
CERT = "let rec @proof : True := trivial; hold n @proof"
OUTER = {
    "fallback": f"if x then {CERT} else (step sorry)",
    "nestedChoice": "if x then let rec @proof : True := trivial; "
    "if y then hold 1 @proof else hold 2 @proof else (step sorry)",
    "alternative": f"match x with | true => {CERT} | false => (step sorry)",
    "statement": f"let _value := {CERT}; (step sorry)",
    "statementInDo": f"Id.run do let _value := {CERT}; return (step sorry)",
    "statementInBy": f"by let _value := {CERT}; exact (step sorry)",
}

INNER = {
    "pairDiscriminants": """match n, x with
  | 0, _ => hold sorry @proof
  | _, _ => hold n @proof""",
    "pairVariable": """let result := match Nat.succ, x with
    | step, true => (step sorry)
    | _, false => hold n @proof
  hold result @proof""",
    "innerMatch": """match some Nat.succ with
  | some step => match x with | true => (step sorry) | false => n
  | none => hold n @proof""",
    "groupedName": """let result := (let step := n; step + 1)
  hold (result + sorry) @proof""",
    "localArrow": """let compute : Bool → Nat
    | true => hold sorry @proof
    | false => hold n @proof
  hold (compute x) @proof""",
    "localIntro": """let compute : Nat → Nat := by
    intro step
    exact step
  hold (compute sorry) @proof""",
    "inlineIntro": """let compute : Nat → Nat := by intro step; exact step
  hold (compute sorry) @proof""",
    "afterLoop": """let mut sum := 0
  for step in [n] do
    sum := sum + step
  return hold (sum + sorry) @proof""",
}

# Each proof may also contain placeholders. Only the subsequent hold
# uses a missing program value.
PROOFS = {
    "byEquation": """@proof : Nat → True
    | 0 => by sorry
    | i+1 => @proof i;""",
    "byMatch": """@proof (i : Nat) : True := match i with
    | 0 => by sorry
    | k+1 => @proof k;""",
    "byConditional": "@proof (_i : Nat) : True := if x then by sorry else trivial;",
    "byInside": """@proof : Nat → True
    | 0 => by cases x with
      | false => skip; exact sorry
      | true => trivial
    | i+1 => @proof i;""",
    "byCases": """@proof (i : Nat) : True := by
    cases i with
    | zero => skip; exact sorry
    | succ _ => trivial""",
    "nestedGroup": "@proof (_i : Nat) : True := "
    "let rec p : True := trivial, q : True := p; have _ := q; sorry;",
}


def cases(proof: str) -> tuple[str, list[tuple[int, str]]]:
    lines: list[str] = [*HEADER.splitlines()]
    expected = []
    programs = OUTER | {k: "let rec @proof : True := trivial\n  " + v for k, v in INNER.items()}
    programs.update({k: "let rec " + v + "\n  hold sorry (@proof n)" for k, v in PROOFS.items()})
    for name, body in programs.items():
        suffix = " Id.run do" if name == "afterLoop" else ""
        lines.extend(
            [
                "/-- Return a certified reading. -/",
                f"def {name} (n : Nat) (step : Nat → Nat) (x y : Bool) : Nat :={suffix}",
            ]
        )
        start = len(lines)
        lines.extend(("  " + body.replace("@proof", proof)).splitlines())
        # Every template marks its single data placeholder in a call,
        # outside any by block or annotation in the helper.
        (line,) = [
            i + 1
            for i in range(start, len(lines))
            if any(
                key in lines[i] for key in ("hold sorry", "step sorry", "compute sorry", "+ sorry")
            )
        ]
        expected.append((line, name))
    return "\n".join(lines) + "\n", expected


class BranchTests(unittest.TestCase):
    def check_pair(self, read):
        first, expected = cases("step")
        second, _ = cases("proofHidden")
        original = read(first, None)
        renamed = read(second, original)
        for report in (original, renamed):
            self.assertEqual(holes(report), expected)
            self.assertFalse(any(f["rule"] == "COR006" for f in report["findings"]))
            for fmt in ("json", "html", "sarif", "text", "markdown"):
                self.assertNotIn("proofHidden", render(report, fmt))
        self.assertEqual(original["score"], renamed["score"])
        self.assertEqual(renamed["comparison"]["retained"], len(original["findings"]))
        self.assertEqual(renamed["comparison"]["new"], 0)
        self.assertEqual(renamed["comparison"]["resolved"], 0)
        self.assertFalse(gate(original, fail_on="error")["passed"])
        self.assertTrue(gate(renamed, fail_on="error")["passed"])

    def test_scope_ends_at_the_correct_parent(self):
        collision = tokens(cases("step")[0])
        distinct = tokens(cases("proofHidden")[0])
        self.assertEqual(collision, distinct)
        self.assertNotIn("proofHidden", str(distinct))
        self.check_pair(lambda s, r: assess({"Branch.lean": s}, baseline=r))

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_compiler_recovers_same_data_positions_and_scope(self):
        self.check_pair(evaluate)
