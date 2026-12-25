"""Named records, direct constructors, aliases and composition in result types."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

LEDGER = """structure Shelf where
  capacity : Nat
def Shelf.fits (s : Shelf) (n : Nat) : Prop := n ≤ s.capacity
def Shelf.Slots (s : Shelf) (_ : Nat) : Type := Fin (s.capacity + 1)
abbrev Stock := Shelf
structure Room where
  east : Stock
structure Store where
  front : Room
def mainStore : Store := ⟨⟨⟨8⟩⟩⟩
def single (x : Nat) : Room := ⟨⟨x⟩⟩
abbrev display := single 3
def backup : Stock := ⟨13⟩
def checkOne : Nat → Prop := backup.fits
def stockOne : Nat → Type := backup.Slots
def units (n : Nat) := n + 1
def fee := 4
class Evidence (p : Prop) : Prop where
  certain : p
class Certified (s : Shelf) where
  [verified : Evidence (s.fits 2)]
class Assigned (s : Shelf) where
  [verified : Evidence (s.fits 2)]
  cost : Nat
"""

RECEIVERS = (
    "backup",
    "mainStore.front.east",
    "display.east",
    "(Shelf.mk 2)",
    "(single 6).east",
)
PAIRS = [
    ("Certified backup", "Assigned backup"),
    ("1 |> units |> checkOne", "1 |> units |> stockOne"),
    ("(checkOne ∘ units) 1", "(stockOne ∘ units) 1"),
    ("(backup.fits ∘ units ∘ units) 1", "(backup.Slots ∘ units ∘ units) 1"),
    ("Nat → checkOne 2", "Nat → stockOne 2"),
    *((f"{value}.fits 1", f"{value}.Slots 1") for value in RECEIVERS),
]


def exercises():
    lines: list[str] = [*LEDGER.splitlines()]
    expected = []
    for i, (proof, data) in enumerate(PAIRS):
        for kind in (proof, data):
            lines.append(f"example : {kind} := by sorry")
            if kind == data:
                expected.append((len(lines), lines[-1].index("sorry") + 1))
        lines.extend(
            [
                f"def count{i} : Nat :=",
                f"  have _ready : {proof} := by sorry",
                f"  let _booking : {data} := by sorry",
                "  fee",
            ]
        )
        expected.append((len(lines) - 1, lines[-2].index("sorry") + 1))
    lines.extend(["#guard fee == 4", "#guard units 2 == 3"])
    return "\n".join(lines) + "\n", expected


INVENTORY = (
    LEDGER
    + """abbrev Shelves := List Shelf
abbrev InStock := List Stock
def roomOk (xs : Shelves) := ∀ x ∈ xs, x.fits 1
def roomData (xs : Shelves) := ∀ x ∈ xs, x.Slots 1
example (xs : Shelves) : roomOk xs := sorry
example (xs : Shelves) : roomData xs := sorry
example (xs : List Shelf) : ∀ x ∈ xs, x.fits 1 := sorry
example (xs : List Shelf) : ∀ x ∈ xs, x.Slots 1 := sorry
example (xs : InStock) : ∀ x ∈ xs, x.fits 1 := sorry
example (xs : InStock) : ∀ x ∈ xs, x.Slots 1 := sorry
"""
)


class ProjectionResults(unittest.TestCase):
    def check(self, reader):
        text, expected = exercises()
        report = reader(text)
        errors = [
            (d["line"], d["column"], d["rule"])
            for d in report["findings"]
            if d["severity"] == "error"
        ]
        self.assertEqual(errors, [(line, column, "COR001") for line, column in expected])
        self.assertEqual(len(expected), 20)
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        expected_rows = [
            i
            for i, row in enumerate(INVENTORY.splitlines(), 1)
            if row.startswith("example") and ("Slots" in row or "roomData" in row)
        ]
        self.assertEqual(len(expected_rows), 3)
        self.assertEqual(
            [
                (d["line"], d["rule"])
                for d in reader(INVENTORY)["findings"]
                if d["severity"] == "error"
            ],
            [(line, "COR001") for line in expected_rows],
        )

    def test_source(self):
        self.check(lambda text: assess({"Store.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
