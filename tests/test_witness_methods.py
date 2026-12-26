"""Keep the inputs of methods called on proofs and on updated values."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

RECEIVER = """def stamp : Nat := 7
def True.ship (_ok : True) (fee : Nat) : Nat := fee + 1
def plain := (True.intro).ship 8
def inlineProof := (let _proofNote := stamp; True.intro).ship 8
def intermediate := (let _proofNote := stamp; True.intro).ship (by exact sorry)
def spelledOut := (show True from let _proofNote := stamp; True.intro).ship (by exact sorry)
def nested (h : True) := (let _proofNote := stamp; h).ship 8
def conditional (b : Bool) := (if b then True.intro else (let _proofNote := stamp; True.intro)).ship 8
def constrained (b : Bool) := (if b then True.intro else (let _proofNote := stamp; sorry)).ship 8
def missing (b : Bool) := (if b then True.intro else (let _proofNote := stamp; sorry)).ship (by exact sorry)
def applied := True.intro.ship (by exact sorry)
def counted := (True.intro).ship (by exact sorry)
def recorded := let ok := True.intro; ok.ship (by exact sorry)
#guard plain == 9
#guard inlineProof == 9
#guard nested True.intro == 9
#guard conditional false == 9
#guard constrained false == 9
"""

UPDATES = """def sample (v : Nat) : Nat :=
  let xs := #[0, 1, 2]
  let args := xs.set 1 v
  if args[*...2].any fun val => val == v then args[1]! else 0

def changed (v : Nat) : Nat :=
  let xs := #[0, 1, 2]
  let args := xs.set 1 v
  args[(by exact sorry : Nat)]!

def stamp : Nat := 3
def manual : Nat :=
  let assign := @Array.set Nat #[3] 0 6
  let xs := assign (let _approved := stamp; by decide)
  xs[0]!

def revised : Nat :=
  let xs := #[0,1]
  let ys := xs.set 0 4
  let zs := ys.set (by exact sorry) 3 (let _approved := stamp; sorry)
  zs[1]!
#guard sample 6 == 6
#guard manual == 6
"""


def update_cases():
    forms = [
        "xs.set 0 4",
        "xs.set (α := Nat) 0 4 (by decide)",
        "Array.set (α := Nat) xs 0 4 (by decide)",
        "@Array.set Nat xs 0 4 (by decide)",
        "_root_.Array.set xs 0 4",
        "Array.set xs 0 4",
        "xs.set (i := 0) (v := 4) (by decide)",
        "Array.set (v := 4) (i := 0) (xs := xs)",
    ]
    text = "def stamp : Nat := 3\n"
    for i, form in enumerate(forms):
        text += f"""
def revised{i} : Nat :=
  let xs := #[0,1]
  let ys := {form}
  let zs := ys.set (by exact sorry) 3 (let _approved := stamp; sorry)
  zs[1]!
"""
    return text


ONLY = """def stamp := 7
def True.ship (_ok : True) (fee : Nat) := fee + 1
def total (b : Bool) :=
  (if b then True.intro else (let _proofNote := stamp; True.intro)).ship 8
#guard total false == 9
"""


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


def expected(text, lines):
    return [
        (no, line.index("sorry") + 1) for no, line in enumerate(text.splitlines(), 1) if no in lines
    ]


class ReceiverCalls(unittest.TestCase):
    def check(self, read):
        report = read(RECEIVER)
        lines = RECEIVER.splitlines()
        self.assertEqual(
            locations(report),
            [(i, lines[i - 1].rindex("sorry") + 1) for i in [5, 6, 10, 11, 12, 13]],
        )
        self.assertEqual(report["summary"]["checks"], 5)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        links = references(report)
        self.assertEqual(sum(v == ["True.ship"] for v in links.values()), 11)
        self.assertNotIn("stamp", {v for values in links.values() for v in values})
        updates = read(UPDATES)
        self.assertEqual(locations(updates), expected(UPDATES, [9, 20]))
        self.assertEqual(updates["summary"]["checks"], 2)
        self.assertEqual(updates["summary"]["uncertain_regions"], 0)
        self.assertTrue(all(not links for links in references(updates).values()))
        forms = update_cases()
        named = read(forms)
        self.assertEqual(locations(named), expected(forms, range(6, 49, 6)))
        self.assertEqual(named["summary"]["uncertain_regions"], 0)
        self.assertTrue(all(not links for links in references(named).values()))
        for fmt in ("html", "json", "text", "markdown", "sarif"):
            self.assertNotIn("_approved", render(named, fmt))
            self.assertNotIn("_approved", render(updates, fmt))
            self.assertNotIn("_proofNote", render(report, fmt))

    def comparison(self, read):
        before = read(ONLY)
        after = read(ONLY.replace("stamp; True.intro", "stamp; sorry"), baseline=before)
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(references(before), references(after))
        self.assertEqual(references(after)["total"], ["True.ship"])
        self.assertEqual(locations(after), [])
        self.assertTrue(gate(after, fail_on="error")["passed"])

    def test_source(self):
        self.check(source)
        self.comparison(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
        self.comparison(evaluate)
