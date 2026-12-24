"""Keep local predicates, their proofs and executable type families distinct."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

EVIDENCE = """def capacity : Nat := 7
theorem holds (k : Nat) : k = k := rfl
def room (n : Nat) : Nat :=
  let Check (k : Nat) : Prop := k = n
  let _ok : Check n := sorry
  n
def count (n : Nat) : Nat :=
  let Check (k : Nat) := k = n
  let _ok := (show Check n from sorry)
  n
def viaBool (n : Nat) : Nat :=
  let Check (k : Nat) : Bool := k == n
  let _ok := (sorry : Check n)
  n
def paired (n : Nat) : Nat :=
  let Valid (k : Nat) (j : Nat) : Prop := k = j
  let _ok := show Valid n n from sorry
  n
def implicit (n : Nat) : Nat :=
  let Valid {α : Type} (k j : α) := k = j
  let _ok : Valid n n := sorry
  n
def localFamily (n : Nat) : Nat :=
  let TypeOf := Nat → Prop
  let Same : TypeOf := fun k => k = n
  let _ok := (sorry : Same n)
  n
def forwarded (n : Nat) : Nat :=
  let Check (k : Nat) : Prop := k = n
  let Second := Check
  let _ok : Second n := sorry
  n
def viaId (n : Nat) : Nat :=
  let Check := id True
  let _ok : Check := sorry
  n
def displayed (n : Nat) : Nat :=
  let Check := show Prop from n = n
  let _ok : Check := sorry
  n
def single : Nat :=
  let Certificate := (show Prop from True)
  let _proof := (show Certificate from sorry)
  1
def ascribed (n : Nat) : Nat :=
  let Check := (n = n : Prop)
  let _ok : Check := sorry
  n
def ascribedId (n : Nat) : Nat :=
  let _ok := (id sorry : True)
  n
def useProof (n : Nat) : Nat :=
  let _ok := (holds capacity : capacity = capacity)
  n
def asArgument (n : Nat) : Nat :=
  (fun (_h : True) => n) (id sorry : True)
def byArrow (n : Nat) : Nat :=
  let Valid : Nat → Prop := fun i => i = n
  let _ok : Valid n := sorry
  n
def buried (n : Nat) : Nat :=
  let Valid (k : Nat) (p : Bool) : Prop := p = true ∧ k = n
  let _ok := show Valid n true from sorry
  n
def throughFrame (n : Nat) : Nat :=
  let _ok := (id (holds capacity) : capacity = capacity)
  n
def curried (n : Nat) : Nat :=
  let Check (m : Nat) := fun k => m = k
  let _ok : Check n n := sorry
  n
def wholeDisplay (n : Nat) : Nat :=
  let Check := id (show Prop from True)
  let _ok : Check := sorry
  n
def throughIdentities : Nat :=
  let Flag := id (_root_.id _root_.True)
  let _ok := (id sorry : Flag)
  5
def throughTactic (n : Nat) : Nat :=
  let Condition := (by exact n = n : Prop)
  let _ok := (show Condition by exact sorry)
  n
def returnedCondition : Nat :=
  let Truth := Id.run do return True
  let _ok : Truth := sorry
  7
def witness := (id sorry : True)

#guard throughIdentities == 5
#guard throughTactic 6 == 6
#guard returnedCondition == 7
#guard curried 2 == 2
#guard wholeDisplay 3 == 3
#guard room 8 == 8
#guard count 8 == 8
#guard viaBool 8 == 8
#guard paired 8 == 8
#guard implicit 8 == 8
#guard localFamily 8 == 8
#guard forwarded 8 == 8
#guard viaId 8 == 8
#guard displayed 8 == 8
#guard single == 1
#guard ascribed 8 == 8
#guard ascribedId 8 == 8
#guard useProof 8 == 8
#guard asArgument 8 == 8
#guard byArrow 8 == 8
#guard buried 8 == 8
#guard throughFrame 8 == 8
"""

PROGRAMS = """def Valid (_ : Nat) : Prop := True
def data (n : Nat) : Nat :=
  let Valid (_ : Nat) : Type := Nat
  (show Valid n by exact sorry)
def inferred (n : Nat) : Nat :=
  let Valid (_ : Nat) := Nat
  (show Valid n from sorry)
def value (n : Nat) : Nat :=
  let True (_ : Nat) : Type := Nat
  let missing : True n := sorry
  missing
def typed (n : Nat) : Nat :=
  let Valid (_ : Nat) : Type := Nat
  (id sorry : Valid n)
def nested (n : Nat) : Nat :=
  let True := Nat
  let v := (id sorry : True)
  v
def returnPayload : Nat :=
  let True := Id.run do return Nat
  (show True from sorry)
def throughIdentities : Nat :=
  let Alias := id (_root_.id Nat)
  (id sorry : Alias)
def writtenType : Nat :=
  let True := (by exact Nat : Type)
  (by exact sorry : True)
def shadowedIdentity : Nat :=
  let id (_ : Prop) := Nat
  let Number := id True
  (sorry : Number)
def display : Nat :=
  let False := show Type from Nat
  (show False by exact sorry)
theorem holdsHere (n : Nat) : n = n := rfl
def product (n : Nat) : Nat × Nat :=
  let _ok := (holdsHere n : n = n)
  (sorry, n)
"""


PARAMETERS = """def threshold := 4
def bounded (i : Nat) : Prop := i ≤ threshold
structure Sensor where
  reading : Nat
  accepts (ok : bounded reading) : Nat
structure Package where
  (reading : Nat)
  (ok : bounded reading)
def withHelper : Nat := aux 3 (by decide)
where
  aux (i : Nat) (_ok : i ≤ threshold) : Nat := i + i
def several : Nat := first 2 (by decide) + second 3 (by decide) (by decide)
where
  first (i : Nat) (_ok : i ≤ threshold) : Nat := i
  second (j : Nat) (_below _also : j ≤ threshold) : Nat := j
def insideBlock : Nat :=
  let accept (i : Nat) (_below _also : i ≤ threshold) := i
  accept 4 (by decide) (by decide)
#guard withHelper == 6
#guard several == 5
#guard insideBlock == 4
"""


def scan(text):
    return assess({"Rates.lean": text})


class LocalFamilies(unittest.TestCase):
    def check_evidence(self, reader):
        result = reader(EVIDENCE)
        self.assertEqual(
            [
                (f["declaration"], f["line"], f["message"])
                for f in result["findings"]
                if f["severity"] == "error"
            ],
            [],
        )
        self.assertEqual(result["summary"]["proofs_excluded"], 2)
        self.assertFalse(result["summary"].get("unconfirmed_checks"))
        self.assertEqual(
            {
                u["name"]: u["references"]
                for u in result["files"][0]["declarations"]
                if u["references"]
            },
            {},
        )

    def check_programs(self, reader):
        result = reader(PROGRAMS)
        self.assertEqual(
            [
                (f["rule"], f["line"], f["column"])
                for f in result["findings"]
                if f["severity"] == "error"
            ],
            [
                ("COR001", i, line.index("sorry") + 1)
                for i, line in enumerate(PROGRAMS.splitlines(), 1)
                if "sorry" in line
            ],
        )

    def check_parameters(self, reader):
        report = reader(PARAMETERS)
        self.assertFalse([f for f in report["findings"] if f["severity"] == "error"])
        file = report["files"][0]
        rows = {u["name"]: u["references"] for u in file["declarations"]}
        for name in ("withHelper", "several", "insideBlock"):
            self.assertEqual(rows[name], ["threshold"])
        for name in ("Sensor", "Package"):
            self.assertIn("bounded", rows[name])
        for line, column, _, _ in file["embedded_ranges"]:
            self.assertIn("by decide", PARAMETERS.splitlines()[line - 1][column - 1 :])

    def test_signatures_remain_visible(self):
        self.check_parameters(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_signatures_compiler(self):
        self.check_parameters(evaluate)

    def test_evidence(self):
        self.check_evidence(scan)

    def test_programs(self):
        self.check_programs(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_evidence_compiler(self):
        self.check_evidence(evaluate)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_programs_compiler(self):
        self.check_programs(evaluate)
