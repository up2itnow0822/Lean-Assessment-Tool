"""Keep explicit result types when operators have competing interpretations."""

import shutil
import unittest

from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

PRICES = """abbrev Meter := Nat → Nat
def Meter.days (_ : Meter) : Nat := 99
def Nat.days (n : Nat) : Nat := n
def asMeter (a b : Nat) : Meter := fun n => Nat.add (Nat.add a b) n

def first (m : Meter) := (id (m 5 + 3)).days
#guard first id == 8
section
local infixl:65 (priority := high) " + " => asMeter
def change (m : Meter) := (id (m 5 + 3)).days
#guard change id == 99
end
def after (m : Meter) := (id (m 5 + 3)).days
#guard after id == 8
section
local instance (priority := high) : HAdd Nat Nat Meter where
  hAdd := asMeter
def switched (m : Meter) := (id (m 5 + 3)).days
#guard switched id == 8
def forced (m : Meter) := (id ((m 5 + 3) : Meter)).days
#guard forced id == 99
end
def last (m : Meter) := (id (m 5 + 3)).days
#guard last id == 8
"""


APPENDS = """def mark := 4
def Vector.days {n : Nat} (_ : Vector Nat n) (count : Nat) (_paid : True) := count
def Array.days (_ : Array Nat) (count : Nat) (_paid : True) := count
def List.days (_ : List Nat) (count : Nat) (_paid : True) := count
def String.days (_ : String) (count : Nat) (_paid : True) := count
def a (v : Vector Nat 3) := (v ++ v).days (by exact sorry) (let _tagKey := mark; sorry)
def b (v : List Nat) := (v ++ v).days (by exact sorry) (let _tagKey := mark; sorry)
def c (v : Array Nat) := (v ++ v).days (by exact sorry) (let _tagKey := mark; sorry)
def d (v : String) := (v ++ v).days (by exact sorry) (let _tagKey := mark; sorry)
def e (v : Vector Nat 3) := (v ++ Vector.replicate 2 4).days (by exact sorry) (let _tagKey := mark; sorry)
def f (v : List Nat) := (v ++ [2]).days (by exact sorry) (let _tagKey := mark; sorry)
def g (v : Array Nat) := (v ++ #[4]).days (by exact sorry) (let _tagKey := mark; sorry)
def h (v : String) := (v ++ "d").days (by exact sorry) (let _tagKey := mark; sorry)
def s (v : String) := (id (v ++ v)).days (by exact sorry) (let _tagKey := mark; sorry)
section
local instance (priority := high) {n m : Nat} :
    HAppend (Vector Nat n) (Vector Nat m) (Vector Nat (n + m)) where
  hAppend := Vector.append
def rightPad (v : Vector Nat 3) :=
  (v ++ Vector.replicate 2 4).days (by exact sorry) (let _tagKey := mark; sorry)
def leftPad (v : Vector Nat 3) :=
  (Vector.replicate 2 4 ++ v).days (by exact sorry) (let _tagKey := mark; sorry)
end
def BitVec.days {n : Nat} (_ : BitVec n) (count : Nat) (_paid : True) := count
def daysInUse (v : BitVec 3) :=
  (v ++ v).days (by exact sorry) (let _tagKey := mark; sorry)
"""

SCOPES = """def Nat.days (n : Nat) := n
def String.days (s : String) := s.length
def countBoth (a b : String) : Nat := a.length + b.length + 9

def first (v : String) := (v ++ v).days
#guard first "ab" == 4
section
local infixr:65 (priority := high) " ++ " => countBoth
def change (v : String) := (v ++ v).days
#guard change "ab" == 13
end
section
local instance (priority := high) : HAppend String String Nat where
  hAppend := countBoth
def switched (v : String) := (v ++ v).days
#guard switched "ab" == 13
def forced (v : String) := ((v ++ v) : Nat).days
#guard forced "ab" == 13
end
def last (v : String) := (v ++ v).days
#guard last "ab" == 4
"""


class MethodOperators(unittest.TestCase):
    def check_append(self, reader):
        result = reader(APPENDS)
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        self.assertEqual(
            locations(result),
            [
                (6, 53),
                (7, 49),
                (8, 50),
                (9, 47),
                (10, 72),
                (11, 51),
                (12, 53),
                (13, 49),
                (14, 52),
                (20, 46),
                (22, 46),
                (26, 27),
            ],
        )
        links = references(result)
        for group, name in (("ae", "Vector"), ("bf", "List"), ("cg", "Array"), ("dhs", "String")):
            for label in group:
                self.assertEqual(links[label], [name + ".days"])
        self.assertEqual(links["daysInUse"], ["BitVec.days"])
        for label in ("rightPad", "leftPad"):
            self.assertEqual(links[label], ["Vector.days"])
        scoped = reader(SCOPES)
        self.assertEqual(scoped["summary"]["checks"], 5)
        self.assertFalse([f["rule"] for f in scoped["findings"] if f["severity"] == "error"])
        links = references(scoped)
        for label in ("first", "last"):
            self.assertEqual(links[label], ["String.days"])
        self.assertEqual(links["forced"], ["Nat.days"])
        return links

    def test_standard_append_and_local_overrides(self):
        links = self.check_append(source)
        self.assertEqual(links["change"], [])
        self.assertEqual(links["switched"], [])

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler_resolves_append(self):
        links = self.check_append(evaluate)
        self.assertEqual(links["change"], ["Nat.days"])
        self.assertEqual(links["switched"], ["Nat.days"])

    def check_reader(self, reader):
        result = reader(PRICES)
        links = references(result)
        self.assertEqual(result["summary"]["checks"], 6)
        self.assertFalse(locations(result))
        for label in ("first", "after", "last"):
            self.assertEqual(links[label], ["Meter", "Nat.days"])
        self.assertEqual(links["forced"], ["Meter", "Meter.days"])
        return links

    def test_source_declines_ambiguous_results(self):
        links = self.check_reader(source)
        self.assertEqual(links["change"], ["Meter"])
        self.assertEqual(links["switched"], ["Meter"])

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler_resolves_both(self):
        links = self.check_reader(evaluate)
        self.assertEqual(links["change"], ["Meter", "Meter.days"])
        self.assertEqual(links["switched"], ["Meter", "Nat.days"])
