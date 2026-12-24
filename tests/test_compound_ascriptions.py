"""Ascribe the whole term without using a condition's binder as its result."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

PREFIX = """def rate := 12
theorem allowed (_ : Nat) : True := trivial
"""

EVIDENCE = (
    PREFIX
    + """def total (enabled : Bool) (n : Nat) : Nat :=
  let _h := (if enabled then allowed rate else sorry : True)
  n
def repeated (b : Bool) (n : Nat) : Nat :=
  let _h := (if b then allowed (if b then n + 1 else n + 1) else sorry : True)
  n
def viaCases (b : Bool) : Nat :=
  let _h := (match b with | true => sorry | false => True.intro : True)
  1
def viaArrow : Nat :=
  let _h := (fun (_ : Nat) => sorry : Nat → True)
  2
def viaLocal : Nat :=
  let _h := (let p := sorry; p : True)
  3
def viaType : Nat :=
  let _h := (let p : True := sorry; p : True)
  4
def viaHave : Nat :=
  let _h := (have p := sorry; p : True)
  5
def branch (n : Nat) :=
  let _h := (if h : n = rate then allowed n else sorry : True)
  n
def forallProof (n : Nat) : Nat :=
  let _h := (if n == rate then sorry else sorry : ∀ i : Nat, i = i)
  n
def arrowProof : Nat :=
  let _h := (fun (_ : Nat) => sorry : forall (_ : Nat), True)
  1
def witness : Nat :=
  let _h := (show ∃ i : Nat, i = 0 from sorry)
  2
def witnessTerm : Nat :=
  let _h := (id sorry : ∃ i : Nat, i = 0)
  3
def multiple : Nat :=
  let _h := (by exact sorry : ∀ i : Nat, ∃ j : Nat, i = j)
  4
def allCases := (if rate == 10 then allowed rate else sorry : True)
def allNatural := (fun (_ : Nat) => sorry : Nat → True)
#guard total false 8 == 8
#guard repeated true 6 == 6
#guard viaCases true == 1
#guard viaArrow == 2
#guard viaLocal == 3
#guard viaType == 4
#guard viaHave == 5
#guard branch 8 == 8
#guard forallProof 7 == 7
#guard arrowProof == 1
#guard witness == 2
#guard witnessTerm == 3
#guard multiple == 4
"""
)

DATA = (
    PREFIX
    + """def plain (b : Bool) : Nat :=
  let True := Nat
  (if b then sorry else 2 : True)
def casesData (b : Bool) : Nat :=
  (match b with | true => sorry | false => 2 : Nat)
def function : Nat → Nat :=
  (fun (_ : Nat) => sorry : Nat → Nat)
def localData : Nat :=
  (let k := sorry; k : Nat)
def boundData : Nat :=
  (have k := sorry; k : Nat)
def condition (n : Nat) : Nat :=
  (if h : n = rate then sorry else n)
def matched (n : Nat) : Nat :=
  (match h : n == rate with | true => sorry | false => n)
def typedLet : Nat := (let _h : True := trivial; sorry)
def typedHave : Nat := (have _h : True := trivial; sorry)
def dependent : Nat → Nat := (fun x => if h : x = rate then sorry else x)
def tuple : Nat × Nat := (sorry, 2)
def allValues : (n : Nat) → Fin (n+1) := (sorry : ∀ n : Nat, Fin (n+1))
def allTruthValues : Nat → Bool := (sorry : forall (_ : Nat), Bool)
def nestedData : Nat := (let _x := (sorry : ∀ _ : Nat, Nat); 2)
def pairWithFunction : Nat × (Nat → Nat) := (sorry, fun k => k)
"""
)


class CompoundAscriptions(unittest.TestCase):
    def check_evidence(self, reader):
        report = reader(EVIDENCE)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(
            [(f["rule"], f["line"]) for f in report["findings"] if f["severity"] == "error"]
        )
        self.assertNotIn("CON008", {d["rule"] for d in report["findings"]})
        self.assertEqual(report["summary"]["proofs_excluded"], 3)
        self.assertEqual(
            [
                (u["name"], u["references"])
                for u in report["files"][0]["declarations"]
                if u["references"]
            ],
            [],
        )

    def check_programs(self, reader):
        report = reader(DATA)
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error"
        ]
        expected = [
            (i, row.index("sorry") + 1, "COR001")
            for i, row in enumerate(DATA.splitlines(), 1)
            if "sorry" in row
        ]
        self.assertEqual(actual, expected)

    def test_evidence(self):
        self.check_evidence(lambda s: assess({"Billed.lean": s}))

    def test_data(self):
        self.check_programs(lambda s: assess({"Billed.lean": s}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_evidence_compiler(self):
        self.check_evidence(evaluate)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_data_compiler(self):
        self.check_programs(evaluate)
