"""Follow the functions supplying a bound, even in the presence of older findings."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

CALLBACKS = """def tariff : Nat := 9
def cap (n : Nat) (_ok : True) : Nat := n + 1
def price (_ok : True) (n : Nat) : Nat := n + 1
def witness (f : True → Nat) (i : Fin (f (let _signedA := tariff; .intro))) := i.val
def amount (f : Nat → Nat) (i : Fin (f sorry)) := i.val
def witness2 (f : True → Nat) (n : Nat) (_h : n ≤ f (let _signedB := tariff; .intro)) := n
def amount2 (f : Nat → Nat) (n : Nat) (_h : n ≤ f sorry) := n
def witness3 (f : True → Nat) (n : Nat) (_h : n = f (let _signedC := tariff; .intro)) := n
def amount3 (f : Nat → Nat) (n : Nat) (_h : n = f sorry) := n
def witness4 (f : True → Nat) : Fin (f (let _signedD := tariff; .intro) + 1) := ⟨0, Nat.zero_lt_succ _⟩
def amount4 (f : Nat → Nat) : Fin (f sorry + 1) := ⟨0, Nat.zero_lt_succ _⟩
def witness5 (i : Fin (let f (_ok : True) := 4; f (let _signedE := tariff; .intro))) := i.val
def amount5 (i : Fin (let f (n : Nat) := n + 1; f sorry)) := i.val
def witness6 (i : Fin (let f := fun (_ok : True) => 4; f (let _signedF := tariff; .intro))) := i.val
def amount6 (i : Fin (let f := fun (n : Nat) => n + 1; f sorry)) := i.val
def witness7 (i : Fin (let f := id (cap 3); f (let _signedG := tariff; .intro))) := i.val
def amount7 (i : Fin (let f := id (price True.intro); f sorry)) := i.val
def witness8 (f : True → Nat) : Nat := f (let _signedH := tariff; .intro)
def amount8 (f : Nat → Nat) : Nat := f sorry
def witness9 (i : Fin (cap 3 (let _signedI := tariff; .intro))) := i.val
def amount9 (i : Fin (price True.intro sorry)) := i.val
#guard witness (cap 3) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard witness2 (cap 3) 2 (of_decide_eq_true rfl) == 2
#guard witness3 (cap 3) 4 rfl == 4
#guard (witness4 (cap 3)).val == 0
#guard witness5 ⟨2, of_decide_eq_true rfl⟩ == 2
#guard witness6 ⟨2, of_decide_eq_true rfl⟩ == 2
#guard witness7 ⟨2, of_decide_eq_true rfl⟩ == 2
#guard witness8 (cap 3) == 4
#guard witness9 ⟨2, of_decide_eq_true rfl⟩ == 2
"""

CALLBACKS_CHECKS = """#guard amount (price True.intro) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard amount2 (price True.intro) 2 (of_decide_eq_true rfl) == 2
#guard amount3 (price True.intro) 4 rfl == 4
#guard (amount4 (price True.intro)).val == 0
#guard amount5 ⟨2, of_decide_eq_true rfl⟩ == 2
#guard amount6 ⟨2, of_decide_eq_true rfl⟩ == 2
#guard amount7 ⟨2, of_decide_eq_true rfl⟩ == 2
#guard amount8 (price True.intro) == 4
#guard amount9 ⟨2, of_decide_eq_true rfl⟩ == 2
"""

FIELDS = """def tariff : Nat := 9
def cap (n : Nat) (_ok : True) : Nat := n + 1
def price (_ok : True) (n : Nat) : Nat := n + 1
structure Checkpoints where
  verify : True → Nat
  limit : Nat → Nat
  first : Fin (verify (let _signed1 := tariff; .intro))
  second : Fin (limit sorry)
  third : Fin (cap 3 (let _signed2 := tariff; .intro))
  fourth : Fin (price True.intro sorry)

def linked (v : Checkpoints) (n : Nat) (_h : n ≤ v.verify (let _signed3 := tariff; .intro)) := n
def linkedValue (v : Checkpoints) (n : Nat) (_h : n ≤ v.limit sorry) := n
def bodyProof (v : Checkpoints) := v.verify (let _signed4 := tariff; .intro)
def bodyValue (v : Checkpoints) := v.limit sorry

section
variable (verify : True → Nat) (limit : Nat → Nat)
def scopedProof (i : Fin (verify (let _signed5 := tariff; .intro))) := i.val
def scopedAmount (i : Fin (limit sorry)) := i.val
end

def localProof (n : Nat) (_ok : ∀ f : True → Nat, n ≤ f (let _signed6 := tariff; .intro)) := n
def localAmount (n : Nat) (_ok : ∀ f : Nat → Nat, n ≤ f sorry) := n
def namedProof (f : (_ok : True) → Nat) (i : Fin (f (_ok := (let _signed7 := tariff; .intro)))) := i.val
def namedAmount (f : (n : Nat) → Nat) (i : Fin (f (n := sorry))) := i.val
def witnessProof (f : True → Nat) (i : Fin (id f (let _signed8 := tariff; .intro))) := i.val
def witnessAmount (f : Nat → Nat) (i : Fin (id f sorry)) := i.val
def savedProof (f : True → Nat) (i : Fin (let g := f; g (let _signed9 := tariff; .intro))) := i.val
def savedAmount (f : Nat → Nat) (i : Fin (let g := f; g sorry)) := i.val
#guard scopedProof (cap 3) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard namedProof (cap 3) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard witnessProof (cap 3) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard savedProof (cap 3) ⟨2, of_decide_eq_true rfl⟩ == 2
"""

FIELDS_CHECKS = """def route : Checkpoints := ⟨cap 3, price True.intro, ⟨2, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩⟩
#guard linked route 2 (of_decide_eq_true rfl) == 2
#guard linkedValue route 2 (of_decide_eq_true rfl) == 2
#guard bodyProof route == 4
#guard bodyValue route == 4
#guard scopedAmount (price True.intro) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard localProof 0 (fun _ => Nat.zero_le _) == 0
#guard localAmount 0 (fun _ => Nat.zero_le _) == 0
#guard namedAmount (price True.intro) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard witnessAmount (price True.intro) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard savedAmount (price True.intro) ⟨2, of_decide_eq_true rfl⟩ == 2
#guard route.first.val + route.second.val + route.third.val + route.fourth.val == 8
"""

BEFORE = """def price (_ok : True) (n : Nat) : Nat := n + 1
def total (f : Nat → Nat) (i : Fin (f 3)) : Nat := i.val + sorry
def partialCost (i : Fin (let f := price True.intro; f 3)) : Nat := i.val + sorry
def directCost (i : Fin (price True.intro 3)) : Nat := i.val + sorry
"""

AFTER = """def price (_ok : True) (n : Nat) : Nat := n + 1
def total (f : Nat → Nat) (i : Fin (f sorry)) : Nat := i.val + sorry
def partialCost (i : Fin (let f := price True.intro; f sorry)) : Nat := i.val + sorry
def directCost (i : Fin (price True.intro 3)) : Nat := i.val + sorry
"""

SIGNED = """def fee : Nat := 9
def cap (n : Nat) (_ok : True) : Nat := n + 1
def seat (i : Fin (let f := cap 3; f (let _signed := fee; .intro))) : Nat := i.val
#guard seat ⟨2, of_decide_eq_true rfl⟩ == 2
"""


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


def positions(text):
    return [
        (i, line.index("sorry") + 1)
        for i, line in enumerate(text.splitlines(), 1)
        if "sorry" in line
    ]


class BoundCallbacks(unittest.TestCase):
    def check(self, read):
        for text, checks, total in [(CALLBACKS, CALLBACKS_CHECKS, 18), (FIELDS, FIELDS_CHECKS, 15)]:
            before = read(text)
            self.assertEqual(len(locations(before)), 9)
            self.assertEqual(locations(before), positions(text))
            self.assertFalse(gate(before, fail_on="error")["passed"])
            after = read(text.replace("sorry", "3") + checks, baseline=before)
            self.assertEqual(after["summary"]["checks"], total)
            self.assertTrue(gate(after, fail_on="error")["passed"])
            self.assertEqual(locations(after), [])
            for report in [before, after]:
                self.assertEqual(report["summary"]["uncertain_regions"], 0)
                self.assertTrue(all("tariff" not in edges for edges in references(report).values()))
                for fmt in ("html", "json", "markdown", "text", "sarif"):
                    self.assertNotIn("_signed", render(report, fmt))
        self.check_gate(read)
        self.check_edit(read)

    def check_gate(self, read):
        before = read(BEFORE)
        after = read(AFTER, baseline=before)
        self.assertEqual(locations(before), [(2, 60), (3, 77), (4, 64)])
        self.assertEqual(locations(after), [(2, 39), (2, 64), (3, 56), (3, 81), (4, 64)])
        self.assertEqual(
            [
                (f["line"], f["column"])
                for f in after["findings"]
                if f["severity"] == "error" and f["state"] == "new"
            ],
            [(2, 39), (3, 56)],
        )
        self.assertFalse(gate(after, fail_on="error")["passed"])

    def check_edit(self, read):
        before = read(SIGNED.replace("(let _signed := fee; .intro)", "True.intro"))
        after = read(SIGNED, baseline=before)
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(references(before), references(after))
        self.assertEqual(references(after)["seat"], ["cap"])
        self.assertTrue(gate(after, fail_on="error")["passed"])
        self.assertNotIn("_signed", render(after, "json"))

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
