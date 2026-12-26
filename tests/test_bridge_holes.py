"""Keep proof-local values private even when Lean has recorded their positions."""

import shutil
import unittest

from lean_assess.compiler import elaborate
from lean_assess.engine import assess, assess_programs
from lean_assess.model import Source
from lean_assess.policy import Policy
from lean_assess.proofs import project
from lean_assess.render import render
from tests.test_signature_order import locations, references

MIXED = """def tariff := 7
def cap (_h : True) (amount : Nat) : Nat := amount + 2
def red (n : Fin (cap sorry sorry)) : Nat := n.val + sorry
def amber (n : Fin (cap (by sorry) (by sorry))) : Nat := n.val + sorry
def green (n : Fin (cap (by admit) (by admit))) : Nat := n.val + sorry
def blue (n : Fin ((fun a => cap (let _proofCost := tariff; sorry) a) sorry)) : Nat := n.val + sorry
def opal (n : Fin (let evaluate := cap; evaluate (by sorry) (by exact sorry))) : Nat := n.val + sorry
def amberProof : True := by sorry
def always (_h : True := by sorry) : Nat := 0
def purple (n : Fin (([2, 3].foldl (fun a b => a + b)) ((by sorry) : Nat))) : Nat := n.val + sorry
def cyan (n : Fin ((fun value : Nat => value + 1) (by admit))) : Nat := n.val + sorry
def index (n : Fin (if (sorry : Nat) = 0 then 1 else 2)) : Nat := n.val + sorry
def greenProof (h : cap sorry sorry = 1) : Nat := 0
def guardProof : Nat := let _cost : cap sorry sorry = 1 := sorry; 0
"""

PROTECTED = """def tariff := 7
def cap (_h : True) (amount : Nat) : Nat := amount + 2
def privateA (n : Fin (cap (let _mask : Nat := sorry; .intro) 2)) : Nat := n.val
def privateB (n : Fin (cap (by let _mask : Nat := (by admit); exact .intro) 2)) : Nat := n.val
def privateC : Nat := let _proof : cap sorry sorry = 1 := sorry; 0
def hidden (n : Fin (cap (by have _secret : cap sorry (by sorry) = 2 := sorry; trivial) 2)) : Nat := n.val
def narrow (n : Fin ([2, 3].foldl (fun a b => a + b) sorry)) : Nat := n.val + sorry
def narrow2 (n : Fin (List.foldl (fun a b => a + b) sorry [2, 3])) : Nat := n.val + sorry
def narrow3 (n : Fin (([2, 3].foldl (fun a b => a + b)) sorry)) : Nat := n.val + sorry
def narrow4 (n : Fin (([2, 3].foldl (fun a b => a + b)) (show Nat from sorry))) : Nat := n.val + sorry
def narrow5 (n : Fin (([2, 3].foldl (fun a b => a + b)) (by exact sorry))) : Nat := n.val + sorry
def narrow6 (xs : List Nat) (n : Fin (xs.foldl (fun a b => a + b) sorry)) : Nat := n.val + sorry
def someValue (n : Fin (Nat.succ (Nat.rec (motive := fun _ => Nat) sorry (fun _ i => i + 1) 5))) : Nat := n.val + sorry
def decideA (n : Fin (if ((by exact sorry) : Nat) = 2 then 4 else 8)) : Nat := n.val + sorry
"""

BRANCHES = """def tariff := 7
def capped (_claim : True) (amount : Nat) : Nat := amount + 2
def tag : Nat := 3
def paint (i : Fin (Nat.rec (motive := fun _ => Nat) sorry (fun _ v => v+1) 1)) := i.val + sorry
def listCase (i : Fin (List.rec (motive := fun _ => Nat) sorry (fun _ _ v => v+1) [3])) := i.val + sorry
def optionCase (i : Fin (Option.rec (motive := fun _ => Nat) sorry (fun _ => 3) (some 2))) := i.val + sorry
def boolCase (i : Fin (Bool.rec (motive := fun _ => Nat) sorry 4 false)) := i.val + sorry
def ascribed (i : Fin (Nat.recOn 2 (motive := fun _ => Nat) (by exact sorry) (fun _ v => v+1))) := i.val + sorry
def cases (i : Fin (Nat.casesOn 2 (motive := fun _ => Nat) (by admit) (fun _ => 2))) := i.val + sorry
def lifted (i : Fin (@Nat.rec (fun _ => Nat) (by sorry) (fun _ v => v+1) 5)) := i.val + sorry
def seed (i : Fin (capped (Nat.rec (motive := fun _ => True) (let _private := tariff; sorry) (fun _ h => h) 0) sorry)) := i.val + sorry
def nested (i : Fin (Nat.rec (motive := fun _ => Nat) (capped (let _private := tariff; sorry) sorry) (fun _ v => v+1) 0)) := i.val + sorry
def marker (i : Fin (Nat.rec (motive := fun _ => Nat) 3 (fun _ v => v + 1) sorry)) := i.val + sorry
def pair (i : Fin (Nat.rec (motive := fun _ => Nat) 3 (fun _ _ => sorry) 1)) := i.val + sorry
def byCases (i : Fin (by cases true <;> exact sorry)) := i.val + sorry
def ind (i : Fin (by first | exact sorry | exact 3)) := i.val + sorry
"""

MIXED_VALUES = [
    (3, 29),
    (3, 54),
    (4, 40),
    (4, 66),
    (5, 40),
    (5, 66),
    (6, 71),
    (6, 96),
    (7, 71),
    (7, 97),
    (10, 61),
    (10, 94),
    (11, 55),
    (11, 81),
    (12, 25),
    (12, 75),
    (13, 31),
]
VISIBLE = [
    (7, 54),
    (7, 79),
    (8, 53),
    (8, 85),
    (9, 57),
    (9, 82),
    (10, 72),
    (10, 98),
    (11, 67),
    (11, 93),
    (12, 67),
    (12, 92),
    (13, 68),
    (13, 115),
    (14, 37),
    (14, 88),
]
BRANCH_VALUES = [
    (4, 54),
    (4, 92),
    (5, 58),
    (5, 100),
    (6, 62),
    (6, 103),
    (7, 58),
    (7, 85),
    (8, 71),
    (8, 108),
    (9, 64),
    (9, 97),
    (10, 50),
    (10, 89),
    (11, 112),
    (11, 131),
    (12, 95),
    (12, 134),
    (13, 76),
    (13, 95),
    (14, 67),
    (14, 89),
    (15, 66),
    (16, 65),
]
TACTIC_VALUES = [(15, 47), (16, 36)]
CASES = [
    (MIXED, MIXED_VALUES, [(14, 47)]),
    (PROTECTED, VISIBLE, [(3, 48), (4, 55), (5, 46), (6, 59)]),
    (BRANCHES, BRANCH_VALUES, []),
]


class BridgeHoles(unittest.TestCase):
    def check(self, r, expected):
        self.assertEqual(locations(r), expected)
        self.assertFalse(any("tariff" in v for v in references(r).values()))
        for kind in ("json", "markdown", "html", "sarif", "text"):
            page = render(r, kind)
            for marker in ("_proofCost", "_mask", "_secret", "_private"):
                self.assertNotIn(marker, page)

    def test_source(self):
        for text, values, _ in CASES:
            self.check(assess({"Readings.lean": text}), values)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_elaboration(self):
        for text, values, private in CASES:
            src = Source("Readings.lean", text)
            sem = elaborate(src)
            extra = TACTIC_VALUES if text == BRANCHES else []
            visible = sorted(values + extra)
            # The compiler can record data inside an excluded proof.
            self.assertEqual(
                sorted(src.at(pos) for pos in sem.value_holes), sorted(visible + private)
            )
            report = assess_programs([project(src, sem)], Policy())
            self.check(report, visible)
            native = [
                (f["line"], f["column"])
                for f in report["findings"]
                if f["rule"] == "COR001" and f["evidence"] == "compiler"
            ]
            self.assertEqual(native, extra)
