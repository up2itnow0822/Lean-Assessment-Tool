"""Default boundaries and type indices must respect the role of each argument."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

APPROVAL = "(by let _approvalNote := auditCode; exact sorry)"
MISSING = "(by exact sorry)"

BILL = f"""set_option linter.unusedVariables false
def auditCode := 26

def shipping (n : Nat := id (a := 3) + {MISSING}) := n
def handling (n : Nat := (id (a := 3)) + {MISSING}) := n
def fare (n : Nat := (let a := 3; a) + {MISSING}) := n
def receipt (n : Nat := (let a := 3; a) + {MISSING}) (_ok : True := {APPROVAL}) := n

def express : ∀ (n : Nat) (fee : Nat := (let a := 3; a) + {MISSING}), Nat
  | n, fee => n + fee

def liftPrice (n : Nat) (_ok : True) := n + 1
def padded (n : Fin (liftPrice (_ok := {APPROVAL}) (n := {MISSING}))) := n.val
def direct (n : Fin (liftPrice {MISSING} {APPROVAL})) := n.val
def first : Fin (liftPrice (_ok := {APPROVAL}) (n := {MISSING})) := ⟨0, Nat.zero_lt_succ _⟩
def indexOf (idx : Fin {MISSING}) := idx.val
def count (xs : Vector (n := {MISSING}) (α := Nat)) := xs.toArray.size
def after (idx : Fin (Nat.succ {MISSING})) := idx.val

namespace Local
abbrev Fin (_ : True) : Type := Nat
def amount (n : Fin {APPROVAL}) := n
def stored (n : _root_.Fin {MISSING}) := n.val
end Local
"""
CHECKS = """#guard shipping == 6
#guard handling == 6
#guard fare == 6
#guard receipt == 6
#guard express 1 == 7
#guard padded ⟨2,of_decide_eq_true rfl⟩ == 2
#guard direct ⟨3,of_decide_eq_true rfl⟩ == 3
#guard first.val == 0
#guard indexOf ⟨2,of_decide_eq_true rfl⟩ == 2
#guard count #v[10,11,12] == 3
#guard after ⟨3,of_decide_eq_true rfl⟩ == 3
#guard Local.amount 8 == 8
#guard Local.stored ⟨2,of_decide_eq_true rfl⟩ == 2
"""


LOCAL = """set_option linter.unusedVariables false
def recordStamp := 7
def delivery (n : Nat) := n + 1
def approval (_ : True) := 8
def truck (n : Nat)
    (_e : (let v := (by let _audit := recordStamp; exact sorry); approval v) = 8)
    (_d : (let v := (by exact sorry); delivery v) = 8)
    (_p : (let v := (by let _audit := recordStamp; exact sorry); let w := v; approval w = 8))
    (_q : (let v := (by exact sorry); let w := v; delivery w = 8))
    (_r : ((fun a => approval a) (by let _audit := recordStamp; exact sorry)) = 8)
    (_s : ((fun a => delivery a) (by exact sorry)) = 8)
    (_t : (let v := (by exact sorry); v = n))
    (_u : (let v := (by let _audit := recordStamp; exact sorry); v = True.intro))
    : Nat := n + 1
"""


class DefaultBoundaries(unittest.TestCase):
    def check_reader(self, reader):
        local = reader(LOCAL)
        self.assertEqual(locations(local), [(7, 31), (9, 31), (11, 44), (12, 31)])
        self.assertEqual(references(local)["truck"], ["approval", "delivery"])
        self.assertNotIn("_audit", render(local, "json"))
        self.assertEqual(local["summary"]["uncertain_regions"], 0)
        pending = reader(BILL)
        expected = [
            (i, s.index(MISSING) + MISSING.index("sorry") + 1)
            for i, s in enumerate(BILL.splitlines(), 1)
            if MISSING in s
        ]
        self.assertEqual(locations(pending), expected)
        messages = [f["message"] for f in pending["findings"] if f["severity"] == "error"]
        self.assertEqual(sum("default argument" in s for s in messages), 5)
        self.assertEqual(sum("in the signature" in s for s in messages), 7)
        repaired = reader(BILL.replace(MISSING, "3") + CHECKS, pending)
        self.assertEqual(locations(repaired), [])
        self.assertEqual(repaired["summary"]["checks"], 13)
        self.assertFalse(repaired["summary"].get("unconfirmed_checks"))
        for r in (pending, repaired):
            self.assertFalse(any("auditCode" in v for v in references(r).values()))
            self.assertEqual(r["summary"]["uncertain_regions"], 0)
            for kind in ("json", "sarif", "markdown", "text", "html"):
                self.assertNotIn("_approvalNote", render(r, kind))
        alternate = reader(BILL.replace(APPROVAL, "True.intro"), pending)
        self.assertEqual(alternate["score"], pending["score"])
        self.assertEqual(alternate["comparison"]["new"], 0)
        self.assertEqual(alternate["comparison"]["resolved"], 0)

    def test_source(self):
        self.check_reader(
            lambda text, baseline=None: assess({"Readings.lean": text}, baseline=baseline)
        )

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_reader(evaluate)
