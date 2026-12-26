"""Recover literal element types without treating local bracket syntax as built in."""

import shutil
import unittest

from lean_assess.render import render
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_init_shapes import expected_sites
from tests.test_signature_order import locations, references

DRAFT = """def proofMarker : Nat := 71
abbrev Fare := True → Nat → Nat
def adult : Fare := fun _ n => n + 1
def fee : Nat := (#v[adult].map (fun f => f (let _proofOnly := proofMarker; sorry) (by exact sorry))).toArray.sum
def value : Nat := (#[adult].map (fun f => f (let _proofOnly := proofMarker; sorry) (by exact sorry))).sum
def group : Vector Nat 2 := #v[(by exact sorry), by exact sorry]
def options : Array Nat := #[(by exact sorry), by exact sorry]
def saved : List Nat := [(by exact sorry), by exact sorry]
def keyed : Vector Fare 1 := #v[adult]
def get : Nat := (keyed.map (fun f => f (let _proofOnly := proofMarker; sorry) (by exact sorry))).toArray.sum
def team : Nat := (#v[adult].get 0) (let _proofOnly := proofMarker; sorry) (by exact sorry)
def written : Nat := (Vector.map (fun f => f (let _proofOnly := proofMarker; sorry) (by exact sorry)) #v[adult]).toArray.sum
"""
GUARDS = """#guard fee == 5
#guard value == 5
#guard group.toArray == #[4, 4]
#guard options == #[4, 4]
#guard saved == [4, 4]
#guard get == 5
#guard team == 5
#guard written == 5
"""
CUSTOM = """def paid (_h : True) := 7
def before : Vector Nat 1 := #v[(by exact sorry)]
section
  local macro (priority := high) "#v[" h:term "]" : term => `(paid $h)
  def hidden : Nat := #v[(by exact sorry)]
  def stillAnArray : Array Nat := #[(by exact sorry)]
end
def after : Vector Nat 1 := #v[(by exact sorry)]
def price : Array (Fin 4) := #[(by exact sorry : 3 = 4) ▸ (1 : Fin 3)]
"""


class SequenceLiterals(unittest.TestCase):
    def verify(self, read):
        repaired = DRAFT.replace("by exact sorry", "4")
        original = read(
            repaired.replace("(let _proofOnly := proofMarker; sorry)", "True.intro") + GUARDS
        )
        self.assertEqual(locations(original), [])
        self.assertEqual(original["summary"]["checks"], 8)
        proof_change = read(repaired)
        self.assertEqual(locations(proof_change), [])
        self.assertEqual(original["score"], proof_change["score"])
        target = expected_sites(DRAFT, "by exact sorry")
        self.assertEqual(len(target), 11)
        result = read(DRAFT, proof_change)
        self.assertEqual(locations(result), target)
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        for report in (result, proof_change, original):
            self.assertFalse(any("proofMarker" in v for v in references(report).values()))
            self.assertNotIn("_proofOnly", render(report, "html"))
            self.assertEqual(references(report)["fee"], ["adult"])
            self.assertEqual(references(report)["written"], ["adult"])
            self.assertEqual(references(report)["team"], ["adult"])
        custom = read(CUSTOM)
        self.assertEqual(locations(custom), [(2, 43), (6, 47), (8, 42)])
        if custom["mode"] == "source":
            self.assertGreater(custom["summary"]["uncertain_regions"], 0)

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)
