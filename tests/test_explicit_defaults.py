"""Locate required data in parameters and bounds without counting proof terms."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

DEFAULTS = """def stamp : Nat := 1
def charge (fee : optParam Nat sorry) : Nat := fee + 1
def receipt (fee : optParam Nat (by exact sorry)) : Nat := fee + 1
def waived (_ok : optParam True (by let _proofNote := stamp; exact sorry)) : Nat := 2
def waived2 (_ok : optParam True (let _proofNote := stamp; sorry)) : Nat := 2
def waived3 (_ok : True := (let _proofNote := stamp; sorry)) : Nat := 2
def original (fee : Nat := sorry) : Nat := fee + 1
def waived4 (_ok : optParam True (let _proofNote := stamp; True.intro)) : Nat := 2
def waived5 (_ok : True := (let _proofNote := stamp; True.intro)) : Nat := 2
#guard waived2 == 2
#guard waived3 == 2
#guard waived4 == 2
#guard waived5 == 2
"""

WRITTEN = """def stamp : Nat := 4
def pay (fee : @_root_.optParam Nat (by exact sorry)) := fee
def paid (h : optParam (default := (let _proofNote := stamp; True.intro)) (α := True)) : Nat := 4
def total (n : optParam (default := sorry) (α := Nat)) := n
def ungrouped (n : optParam Nat (default := sorry)) := n
def atFirst : optParam Nat (by exact sorry) → Nat := fun n => n
def atNext : (h : optParam True (by let _proofNote := stamp; exact sorry)) → Nat := fun _ => 8
def callback (f : optParam Nat (by exact sorry) → Nat) : Nat := f 8
def coupon (f : optParam True (by let _proofNote := stamp; exact sorry) → Nat) : Nat := f True.intro
def paidLater (P : Prop) (x : P) (a : optParam P (let _proofNote := stamp; x)) := 3
def cheap (x : optParam Nat stamp) (stamp : Nat) := x + stamp
def shadowed (optParam : Type → Nat → Type) (_x : optParam Nat stamp) := 4
section
variable (optParam : Type → Nat → Type)
def shadowed2 (_x : optParam Nat stamp) := 3
def trusted (x : _root_.optParam Nat sorry) := x
end
def localFee : Nat :=
  let price (n : optParam Nat (by exact sorry)) := n + 1
  price 8
def localProof : Nat :=
  let price (_n : optParam True (let _proofNote := stamp; sorry)) := 4
  price True.intro
#guard paid == 4
#guard atNext True.intro == 8
#guard localProof == 4
"""

INDICES = """def stamp : Nat := 8
def bound (n : Nat) (_ok : True) : Nat := n + 1
def first (x : Fin (bound 2 (let _proofNote := stamp; True.intro))) : Nat := x.val
def second (x : Fin (bound 2 (let _proofNote := stamp; sorry))) : Nat := x.val
def third (x : Fin (bound 2 (by let _proofNote := stamp; trivial))) : Nat := x.val
def fourth (x : Fin (bound 2 (by let _proofNote := stamp; exact sorry))) : Nat := x.val
def ascertained (x : Fin (bound 2 (by let _proofNote := stamp; exact True.intro))) : Nat := x.val
def vector (x : Vector Nat (bound 2 (let _proofNote := stamp; True.intro))) : Nat := x.size
def cash (n : Nat) (_ok : n ≤ bound (by exact sorry) (let _proofNote := stamp; True.intro)) : Nat := n
def charge (n : Nat) (_ok : n = bound (by exact sorry) (let _proofNote := stamp; True.intro)) : Nat := n
def coupon (n : Nat) (_ok : n ≤ bound sorry (let _proofNote := stamp; True.intro)) : Nat := n
def repaired (n : Nat) (_ok : n ≤ bound 3 (let _proofNote := stamp; True.intro)) : Nat := n
#guard first ⟨2, by decide⟩ == 2
#guard second ⟨2, by decide⟩ == 2
#guard third ⟨2, by decide⟩ == 2
#guard fourth ⟨2, by decide⟩ == 2
#guard ascertained ⟨2, by decide⟩ == 2
#guard vector #v[1,2,3] == 3
#guard repaired 3 (by decide) == 3
"""

BOUNDS = """def fee (n : Nat) (_ok : n <= sorry) := n
def cap (n : Nat) (_ok : sorry ≥ n) := n
def floor1 (n : Nat) (_ok : n < (by exact sorry)) := n
def floor2 (n : Nat) (_ok : LT.lt n sorry) := n
def floor3 (n : Nat) (_ok : @LT.lt Nat _ n sorry) := n
def floor4 (n : Nat) (_ok : n ∈ [sorry,1]) := n
def floor5 (n : Nat) (_ok : sorry ∈ [1,n]) := n
def floor6 (n : Nat) (_ok : (n < sorry ∧ n ≠ 0)) := n
def floor7 (n : Nat) (_ok : ∀ i : Nat, i ≤ sorry) := n
def floor8 (n : Nat) (_ok : n < ((sorry : Nat) + 1)) := n
def floor9 (n : Nat) (_ok : n ≤ sorry + 1) := n
"""


METHODS = """structure Meter where
  base : Nat
def stamp : Nat := 3
def Meter.bound (x : Meter) (n : Nat) (_ok : True) : Nat := x.base + n
def billed (x : Meter) (i : Fin (x.bound sorry (let _proofNote := stamp; True.intro))) := i.val
def cleared (x : Meter) (_ok : x.bound 2 (let _proofNote := stamp; sorry) < 7) := x.base
def saved (x : Meter) (_ok : Meter.bound x (by exact sorry) True.intro < 7) := x.base
#guard cleared ⟨3⟩ (by decide) == 3
"""


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


def expected(text, lines):
    return [
        (no, line.index("sorry") + 1) for no, line in enumerate(text.splitlines(), 1) if no in lines
    ]


class ExplicitDefaults(unittest.TestCase):
    def check(self, read):
        for text, lines in [
            (DEFAULTS, [2, 3, 7]),
            (WRITTEN, [2, 4, 5, 6, 8, 16, 19]),
            (INDICES, [9, 10, 11]),
            (BOUNDS, range(1, 12)),
            (METHODS, [5, 7]),
        ]:
            with self.subTest(text=text[:38], lines=lines):
                report = read(text)
                self.assertEqual(locations(report), expected(text, lines))
                self.assertFalse(gate(report, fail_on="error")["passed"])
                for kind in ("html", "json", "text", "markdown", "sarif"):
                    self.assertNotIn("_proofNote", render(report, kind))
                refs = references(report)
                self.assertEqual(
                    [name for name, links in refs.items() if "stamp" in links],
                    ["cheap", "shadowed", "shadowed2"] if text == WRITTEN else [],
                )
                if text == INDICES:
                    self.assertEqual(sum("bound" in links for links in refs.values()), 10)
                    self.assertEqual(report["summary"]["checks"], 7)
                else:
                    self.assertEqual(report["summary"]["uncertain_regions"], 0)

    def regression(self, read):
        text = """def fee (n : optParam Nat 5) : Nat := n + sorry
def cap (n : Nat) (_ok : n < 5) : Nat := n + sorry
def price (n : Nat) (_ok : n ∈ [1,5]) : Nat := n + sorry
"""
        before = read(text)
        self.assertEqual(len(locations(before)), 3)
        changed = text.replace("5", "sorry")
        after = read(changed, baseline=before)
        self.assertFalse(gate(after, fail_on="error")["passed"])
        self.assertEqual(
            locations(after),
            [
                (no, column)
                for no, line in enumerate(changed.splitlines(), 1)
                for column in (line.index("sorry") + 1, line.rindex("sorry") + 1)
            ],
        )
        self.assertEqual(
            sum(f["state"] == "new" and f["severity"] == "error" for f in after["findings"]), 3
        )

    def test_source(self):
        self.check(source)
        self.regression(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
        self.regression(evaluate)
