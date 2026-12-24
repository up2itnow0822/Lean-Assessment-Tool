"""Local type names must never exchange programming errors for proof diagnostics."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

MISSING = """def Permit : Prop := True
def ordinary : Nat :=
  let True := Nat
  let n := (sorry : True)
  n
def viaTypedBy : Nat :=
  let Ticket := Nat
  id (by exact sorry : Ticket)
def mixed : Nat × Nat :=
  let Ticket := True
  ((fun (_ : Ticket) => 1) (by trivial : Ticket),
   (sorry : Nat))
def nestedPair : Nat × Nat :=
  (1, (sorry : Nat))
def simple : Nat := let True := Nat; (show True from sorry)
def grouped : Nat := let False := (Nat); ((show False from sorry) + 1)
def tactic : Nat :=
  let True := Nat
  (show True by exact sorry)
def custom : Nat :=
  let Permit := Nat
  let value := show Permit from sorry
  value
def implicitName : Nat :=
  let True := Nat
  let count : True := sorry
  count
def explicitName : Nat :=
  let True : Type := Nat
  (show True from sorry)
def lambdaType : Nat :=
  (fun (True : Type) => (show True from sorry)) Nat
def lambdaTactic : Nat :=
  (fun (False : Type) => (show False by exact sorry)) Nat
def chain : Nat :=
  let T := Nat
  let True := T
  let False := True
  (show False by exact sorry)
"""

CLOSED = """def lemmaLike := ((sorry : True))
def ascribed : Nat :=
  let Ticket := True
  let _h := (sorry : Ticket)
  let _h := (by exact sorry : Ticket)
  let _h := (sorry : 3 = 3)
  let _h := ((sorry : Ticket) : Ticket)
  4
def evidenceOperand : Nat :=
  let Ticket : Prop := True
  (fun (_ : Ticket) => 2) (sorry : Ticket)
def live : Nat := 6
def hidden : Nat := 72
def evidence : Nat :=
  let Certificate : Prop := True
  let _ok := show Certificate from sorry
  3
def inferred : Nat :=
  let Certificate := True
  let _ok := show Certificate from sorry
  3
def aliasProof : Nat :=
  let Certificate := True
  let Nat := Certificate
  let _ok := (show Nat from sorry)
  3
def annotation : Nat :=
  let Ticket := True
  let _ok : Ticket := sorry
  3
def proofBody (p : Bool) (n : Nat) : Nat :=
  let Certificate : Prop := True
  let _ok := (show Certificate from
    (fun (_ : Nat) => True.intro) (if p then n + 1 else n + 1))
  let _other := show Certificate from (fun (_ : Nat) => True.intro) hidden
  n
def shownUse : Nat :=
  let True := Nat
  (show True from live)
def restore : Nat :=
  let count := (let True := Nat; (show True from live))
  let _ok := show True from sorry
  count
def innerShadow : Nat :=
  let True := Nat
  let n := (let True := _root_.True; let _h := show True from sorry; 4)
  let _global := show _root_.True from sorry
  (show True from live) + n
def lambdaProof : Nat :=
  (fun (Certificate : Prop) => let _ok := show Certificate from sorry; 3) True

#guard ascribed == 4
#guard evidenceOperand == 2
#guard evidence == 3
#guard inferred == 3
#guard aliasProof == 3
#guard annotation == 3
#guard proofBody true 7 == 7
#guard shownUse == 6
#guard restore == 6
#guard innerShadow == 10
#guard lambdaProof == 3
"""


SCALARS = """namespace NNReal
scoped notation "ℝ≥0" => Nat
end NNReal
namespace ENNReal
scoped notation "ℝ≥0∞" => Nat
end ENNReal
namespace NNRat
scoped notation "ℚ≥0" => Nat
end NNRat
"""

IMPORTED = """section
open scoped NNReal ENNReal NNRat
def sampleZero := (0 : ℝ≥0)
def incomplete := (sorry : ℝ≥0)
def extended : ℝ≥0∞ := sorry
def fraction : Nat := id (by exact sorry : ℚ≥0)
def shown := (show ℝ≥0∞ from sorry)
def packed : List ℝ≥0 := [sorry]
def comparison (ℝ : Nat) : Nat :=
  let _h := (sorry : ℝ ≥ 0)
  let _proof := (sorry : ℝ = 4)
  ℝ
end
def outside (ℝ : Nat) : Nat :=
  let _p := (sorry : ℝ≥0)
  8
#guard sampleZero == 0
#guard comparison 1 == 1
#guard outside 2 == 8
"""


def scan(source):
    return assess({"Quota.lean": source})


class LocalTypes(unittest.TestCase):
    def missing(self, reader):
        report = reader(MISSING)
        issues = [d for d in report["findings"] if d["severity"] == "error"]
        self.assertEqual(
            [(d["line"], d["column"], d["rule"]) for d in issues],
            [
                (i, line.index("sorry") + 1, "COR001")
                for i, line in enumerate(MISSING.splitlines(), 1)
                if "sorry" in line
            ],
        )

    def evidence(self, reader):
        report = reader(CLOSED)
        self.assertEqual(
            [
                (f["declaration"], f["rule"], f["line"])
                for f in report["findings"]
                if f["severity"] == "error" or f["rule"] == "CON008"
            ],
            [],
        )
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertEqual(report["summary"]["proofs_excluded"], 1)
        self.assertEqual(
            {
                u["name"]: u["references"]
                for u in report["files"][0]["declarations"]
                if u["references"]
            },
            {"shownUse": ["live"], "restore": ["live"], "innerShadow": ["live"]},
        )

    def scalars(self, report):
        self.assertEqual(
            [(f["rule"], f["declaration"]) for f in report["findings"] if f["severity"] == "error"],
            [
                ("COR001", name)
                for name in ("incomplete", "extended", "fraction", "shown", "packed")
            ],
        )
        self.assertEqual(report["summary"]["proofs_excluded"], 0)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))

    def test_imported_scalar_symbols_are_types_only_in_scope(self):
        self.scalars(scan(IMPORTED))
        self.scalars(scan(SCALARS + IMPORTED))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_real_notation_and_comparison_parse_differently(self):
        self.scalars(evaluate(SCALARS + IMPORTED))

    def test_program_holes_keep_locations(self):
        self.missing(scan)

    def test_evidence_is_out_of_scope(self):
        self.evidence(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted_program_holes_keep_locations(self):
        self.missing(evaluate)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted_evidence_is_out_of_scope(self):
        self.evidence(evaluate)
