"""Tactic sequences and grouped receivers must preserve real program dependencies."""

import shutil
import unittest

from lean_assess.engine import assess
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

WRAPPERS = (
    "all_goals exact price",
    "any_goals exact price",
    "focus exact price",
    "try exact price",
    "repeat exact price",
    "first | (exact price) | (exact price)",
    "solve | exact price",
    "focus (exact price)",
    "(all_goals (exact price))",
    "with_reducible exact price",
    "with_reducible_and_instances exact price",
    "with_unfolding_all exact price",
    "with_unfolding_none exact price",
    "cases true <;> all_goals exact price",
    "cases true <;> (exact price)",
    "cases true\n  all_goals exact price",
)


def wrapped():
    rows = ["def exact : Nat := 8", "def price : Nat := 4", "def first : Nat := 3"]
    links = {"exact": [], "price": [], "first": []}
    for i, block in enumerate(WRAPPERS):
        by = "by\n  " if "\n" in block else "by "
        rows.append(f"def charge{i} : Nat := {by}{block}")
        rows.append(f"#guard charge{i} == 4")
        links[f"charge{i}"] = ["price"]
        if "\n" not in block:
            rows.append(f"def limit{i} (x : Fin ({by}{block})) : Nat := x.val")
            rows.append(f"#guard limit{i} ⟨1, by decide⟩ == 1")
            links[f"limit{i}"] = ["price"]
    rows.extend(
        [
            "def both : Nat := by focus exact (price + exact)",
            "def wrappedFirst : Nat := by all_goals exact first",
            "def nested : Nat := by first | (exact (exact + first)) | exact 0",
            "def normal : Nat := by exact (exact)",
            "#guard both == 12",
            "#guard wrappedFirst == 3",
            "#guard nested == 11",
            "#guard normal == 8",
        ]
    )
    links.update(
        both=["exact", "price"], wrappedFirst=["first"], nested=["exact", "first"], normal=["exact"]
    )
    return "\n".join(rows) + "\n", links


METERS = """def List.toll (xs : List Nat) : Nat := xs.length + 2
def Array.fare (xs : Array Nat) : Nat := xs.size + 2
def toll : Nat := 10
def fare : Nat := 11
def rate : Nat := 7
def charge (i : Fin ([3].toll)) := i.val + rate
def direct (i : Fin (List.toll [3])) := i.val + rate
def count (i : Fin (#[1, 2].fare)) := i.val
def after (i : Fin (([1, 2]).toll)) := i.val
def typed (i : Fin (([2] : List Nat).toll)) := i.val
def grouped (xs : List Nat) (i : Fin ((xs).toll)) := i.val
def reserve : Fin ([3].toll) := ⟨1, by decide⟩
def total : Nat := [3].toll + toll
def unit : Nat := #[2].fare + fare
def keep (i : Fin (let _p : [3].toll = 3 := rfl; 5)) := i.val
#guard charge ⟨1, by decide⟩ == 8
#guard direct ⟨1, by decide⟩ == 8
#guard count ⟨1, by decide⟩ == 1
#guard after ⟨1, by decide⟩ == 1
#guard typed ⟨1, by decide⟩ == 1
#guard grouped [1] ⟨1, by decide⟩ == 1
#guard reserve.val == 1
#guard total == 13
#guard unit == 14
#guard keep ⟨1, by decide⟩ == 1
"""


BOOLEAN = """def List.inStock (xs : List Nat) : Bool := xs.length == 2
def Array.available (xs : Array Nat) : Bool := xs.size == 2
def List.Rack (xs : List Nat) : Type := Fin (xs.length + 1)
def one : [1, 2].inStock := by let _mask := 1; sorry
def two : ([3,4]).inStock := rfl
def three : ([1,2] : List Nat).inStock := rfl
def four : #[1,2].available := rfl
def five : ![1].inStock := rfl
def six : List.inStock [1,2] := rfl
def seven : [1, 2].Rack := ⟨0, by decide⟩
def eight := [1,2].inStock
def nine : (#[1,2]).available := by decide
def ten (xs : List Nat) (h : xs.inStock) : (xs).inStock := h
def eleven : Fin (if [1,2].inStock then 3 else 1) := ⟨0, by decide⟩
#guard [1,2].inStock
"""


class ReceiverPaths(unittest.TestCase):
    def check_predicates(self, read):
        report = read(BOOLEAN)
        self.assertEqual(report["summary"]["proofs_excluded"], 8)
        self.assertEqual(report["summary"]["checks"], 1)
        self.assertEqual(locations(report), [])
        self.assertEqual(
            references(report),
            {
                "List.inStock": [],
                "Array.available": [],
                "List.Rack": [],
                "seven": ["List.Rack"],
                "eight": ["List.inStock"],
                "eleven": ["List.inStock"],
            },
        )

    def check(self, read):
        self.check_predicates(read)
        text, links = wrapped()
        report = read(text)
        self.assertEqual(locations(report), [])
        self.assertEqual(references(report), links)
        self.assertEqual(report["summary"]["checks"], 35)
        meters = read(METERS)
        self.assertEqual(locations(meters), [])
        self.assertEqual(meters["summary"]["checks"], 10)
        edges = references(meters)
        for key in ("charge", "direct"):
            self.assertEqual(edges[key], ["List.toll", "rate"])
        for key in ("after", "typed", "grouped", "reserve"):
            self.assertEqual(edges[key], ["List.toll"])
        self.assertEqual(edges["count"], ["Array.fare"])
        self.assertEqual(edges["unit"], ["Array.fare", "fare"])
        self.assertEqual(edges["total"], ["List.toll", "toll"])
        self.assertEqual(edges["keep"], [])

    def test_source(self):
        self.check(lambda s: assess({"Readings.lean": s}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check(evaluate)
