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


PROOF_TERMS = (
    "(match b, c with | true, true => allowed rate | _, _ => sorry : True)",
    "(match x : b, y : c with | true, true => sorry | _, _ => allowed rate : True)",
    "(show True from match b, c with | true, true => allowed rate | _, _ => sorry)",
    "(show True by exact match b, c with | true, true => sorry | _, _ => allowed rate)",
    "(show let P := True; P from sorry)",
    "(show if b then True else False from have z := sorry; z)",
    "(show Nat from have _h : True := sorry; 1)",
    "(sorry : if b then True else False)",
    "(by first | exact sorry | exact allowed rate : True)",
    "(by solve | exact sorry : True)",
    "(by first | exact sorry | exact sorry : if c then True else False)",
    "(by exact sorry : if _h : b = true then True else False)",
    "(if h : b then sorry else sorry : if c then True else False)",
    "(id sorry : match b, c with | true, true => True | _, _ => False)",
    "(have z := sorry; z : ∀ n : Nat, if b then n = n else True)",
)
VALUE_TERMS = (
    "(match b, c with | true, true => rate | _, _ => sorry : Nat)",
    "(match x : b, y : c with | true, true => sorry | _, _ => rate : Nat)",
    "(show Nat from match b, c with | true, true => rate | _, _ => sorry)",
    "(show Nat by exact match b, c with | true, true => sorry | _, _ => rate)",
    "(show let T := Nat; T from sorry)",
    "(show if b then Nat else Unit from have z := sorry; z)",
    "(show Nat from (have z := sorry; z))",
    "(have z := sorry; z : if b then Nat else Unit)",
    "(by first | exact sorry | exact 0 : Nat)",
    "(by solve | exact sorry : Nat)",
    "(by first | exact sorry | exact sorry : if c then Nat else Int)",
    "(by exact sorry : if _h : b = true then Nat else Fin 3)",
    "(if h : b then sorry else sorry : if c then Bool else String)",
    "(have z := sorry; z : match b, c with | true, true => Nat | _, _ => Unit)",
    "(have z := sorry; z : let T := Nat; T)",
    "(show Nat from match b, c with | true, true => rate | _, _ => 0, (sorry : Nat))",
    "(if h : b then rate else 0, if _h : c then sorry else 0)",
)


def choices():
    lines = [PREFIX.rstrip()]
    links = {"rate": []}
    for i, value in enumerate((*PROOF_TERMS, *VALUE_TERMS)):
        title = f"trial{i}"
        lines.extend([f"def {title} (b c : Bool) : Nat :=", f"  let _v := {value}", "  1"])
        if i < len(PROOF_TERMS):
            lines.extend([f"#guard {title} true true == 1", f"#guard {title} false false == 1"])
        links[title] = ["rate"] if "rate" in value and i >= len(PROOF_TERMS) else []
    return "\n".join(lines) + "\n", links


class BranchTypes(unittest.TestCase):
    def compare(self, reader):
        text, links = choices()
        report = reader(text)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error"
        ]
        target = [
            (i, k + 1, "COR001")
            for i, row in enumerate(text.splitlines(), 1)
            if row.removeprefix("  let _v := ") in VALUE_TERMS
            for k in range(len(row))
            if row.startswith("sorry", k)
        ]
        self.assertEqual(actual, target)
        units = report["files"][0]["declarations"]
        self.assertEqual({r["name"]: r["references"] for r in units}, links)

    def test_source(self):
        self.compare(lambda text: assess({"Choices.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate)
