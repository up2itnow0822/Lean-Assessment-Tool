"""Proof results keep their role through ordinary term constructors."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

RESULTS = """def tagged (ok : True) := let h := ok; h
def copied (ok : True) := let h := open Nat in ok; h
def wrapped (ok : True) := ((ok))
def constant := fun (ok : True) => ok
def applyLocal (ok : Nat → True) := ok 1
def useLocal (ok : Nat → True) := ok
def use (ok : True) := id ok
def choice (b : Bool) (h : True) := if b then h else h
def returned (h : True) := by exact h
def ignoredBy (h : True) := let _n := 1; h
def binder : Nat := let _ok := fun (h : True) => h; 8
def withLet (h : True) : Nat := let _ok := let k := h; k; 8
def withCall (ok : Nat → True) : Nat := let _x := ok 1; 4
def savedBy (h : True) : Nat := let _x := id h; 11
def savedData (ok : Nat → Nat) := ok (sorry : Nat)
def savedFun (ok : True) : True → Nat := fun _ => (sorry : Nat)
def sortVal := fun (_ : Nat) => True
def dataResult (h : True) := let k := h; let _ := k; (sorry : Nat)
def bound (f : Nat → Nat) := f 5
def amount : Nat := (sorry : Nat)
def view (h : True) := let _k : True := h; amount
#guard binder == 8
#guard withCall (fun _ => True.intro) == 4
#guard bound id == 5
#guard withLet True.intro == 8
"""

CONTROLS = """def fee := 11
def plain (ok : Nat) := let h := ok; h
def localCost (ok : True) := let ok := fee; let h := ok; h
def asFunction := fun (_ : True) => (sorry : Nat)
def pick (b : Bool) := if b then fee else (sorry : Nat)
def step (h : True) := let ok := h; ok |> fun _ => (sorry : Nat)
def via (h : True) := let ok := h; (PLift.up ok, fee)
def localId (h : True) := let id := fun (_ : True) => fee; id h
def testId (id : True → Nat) (h : True) := id h
def testPipe (h : True) := id h |> fun _ => (sorry : Nat)
def shadowFun (h : True) := fun (h : Nat) => h
def shadowNum (h : True) := let h := 4; h
def select (ok : Nat) := by exact ok
def fromIdentity (ok : Nat) := id ok
def checked (h : True) : Nat := let x := id h |> fun _ => (sorry : Nat); x
def use (h : True) := let _ok := let k := h; k; (sorry : Nat)
#guard plain 2 == 2
#guard localCost True.intro == 11
#guard localId True.intro == 11
#guard testId (fun _ => 4) True.intro == 4
#guard shadowFun True.intro 3 == 3
#guard shadowNum True.intro == 4
#guard fromIdentity 4 == 4
"""


class ReturnedProofs(unittest.TestCase):
    def inspect(self, report):
        file = report["files"][0]
        self.assertEqual(file["proof_ranges"], [[i, i] for i in range(1, 11)])
        self.assertEqual({u["line"] for u in file["declarations"]}, set(range(11, 22)))
        self.assertEqual(
            [s for s in file["embedded_ranges"] if 11 <= s[0] <= 14],
            [[11, 21, 11, 52], [12, 33, 12, 58], [13, 41, 13, 56], [14, 33, 14, 48]],
        )
        self.assertEqual(
            [
                (r["rule"], r["line"], r["column"])
                for r in report["findings"]
                if r["severity"] == "error"
            ],
            [("COR001", 15, 39), ("COR001", 16, 52), ("COR001", 18, 55), ("COR001", 20, 22)],
        )
        self.assertEqual(
            [(d["name"], d["references"]) for d in file["declarations"] if d["references"]],
            [("view", ["amount"])],
        )
        self.assertEqual(report["summary"]["checks"], 4)

    def controls(self, report):
        file = report["files"][0]
        self.assertEqual(file["proof_ranges"], [])
        self.assertEqual({u["line"] for u in file["declarations"]}, set(range(1, 17)))
        self.assertEqual(
            [(r["line"], r["column"]) for r in report["findings"] if r["severity"] == "error"],
            [
                (i, s.index("sorry") + 1)
                for i, s in enumerate(CONTROLS.splitlines(), 1)
                if "sorry" in s
            ],
        )
        self.assertEqual(
            [d["name"] for d in file["declarations"] if "fee" in d["references"]],
            ["localCost", "pick", "via", "localId"],
        )
        self.assertEqual(report["summary"]["checks"], 7)

    def test_source(self):
        self.inspect(assess({"Results.lean": RESULTS}))
        self.controls(assess({"Cases.lean": CONTROLS}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.inspect(evaluate(RESULTS))
        self.controls(evaluate(CONTROLS))
