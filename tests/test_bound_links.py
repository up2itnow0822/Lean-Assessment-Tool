"""A label on a named input cannot create a dependency in a type."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


LABELS = """def fee : Nat := 7
def seats (fee : Nat) : Nat := fee + 1
def seat (i : Fin (seats (fee := 3))) : Nat := i.val
def total (i : Fin (seats (fee := fee))) : Nat := i.val
def seatDirect (i : Fin (seats 3)) : Nat := i.val
def capacity : Nat := seats (fee := 3)
def raw (n : Nat) (_eq : n = seats (fee := 3)) : Nat := n
def returnSeat : Fin (seats (fee := 3)) := ⟨0, by decide⟩
def checkSeat (flag : Bool) (i : Fin (if flag then seats (fee := 3) else 1)) := i.val
def seats2 (fee : Nat) : Nat := fee * 2
structure Checkout where
  fee : Nat
  seats : Nat
  stock : Fin (seats2 (fee := seats))
#guard seat ⟨2, by decide⟩ == 2
#guard total ⟨7, by decide⟩ == 7
#guard seatDirect ⟨2, by decide⟩ == 2
#guard capacity == 4
#guard raw 4 rfl == 4
#guard returnSeat.val == 0
#guard checkSeat true ⟨2, by decide⟩ == 2
"""


EDGE = """def fee : Nat := 7
def seats (fee : Nat) : Nat := fee + 1
def a1 : Nat := 1
def a2 : Nat := 2
def a3 : Nat := 3
def a4 : Nat := 4
def a5 : Nat := 5
def a6 : Nat := 6
def a7 : Nat := 7
def a8 : Nat := 8
def a9 : Nat := 9
def total (i : Fin (seats (fee := 3))) : Nat :=
  i.val + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9
#guard total ⟨3, by decide⟩ == 48
"""


TACTICS = """def cases (n : Nat) := n + 1
def exact (n : Nat) := n + 2
def first (n : Nat) := n + 3
def refine (n : Nat) := n + 4
def useA : Nat := cases 1
def useB : Nat := by exact cases 1
def useC : Nat := by exact exact 1
def useD : Nat := by refine first 1
def useE : Nat := by exact refine 1
def useF : Nat := by exact (match some 3 with | some x => cases x | none => 1)
def bare : Nat := by cases true <;> exact 3
def scalar (i : Fin (by cases true <;> exact 5)) := i.val
def select (i : Fin (by first | exact 5 | exact 7)) := i.val
def mixed (i : Fin (by exact cases 1)) := i.val
def refined (i : Fin (by refine exact 5)) := i.val
def ordered (i : Fin (by cases true <;> exact cases 2)) := i.val
def timed : Nat := by
  cases true
  next => exact 2
  next => exact 3
#guard useA == 2
#guard useB == 2
#guard useC == 3
#guard useD == 4
#guard useE == 5
#guard useF == 4
#guard bare == 3
#guard scalar ⟨1, by decide⟩ == 1
#guard select ⟨3, by decide⟩ == 3
#guard mixed ⟨1, by decide⟩ == 1
#guard refined ⟨4, by decide⟩ == 4
#guard ordered ⟨2, by decide⟩ == 2
#guard timed == 3
def again : Nat := by
  exact id
    cases 4
def receipt : Nat := by
  exact id
    (cases 5)
def listed : Nat := by
  exact [1,
    (cases 2)].length
def onOther : Nat := by
  have _q : True := by trivial
  exact cases 1
def forced : Nat := by
  let p := 5
  exact id <|
    cases p
def wrapped : Nat := by { exact cases 9 }
def attached (i : Fin (by { exact first 4 })) := i.val
"""


class BoundLinks(unittest.TestCase):
    def check_tactic_names(self, read):
        report = read(TACTICS)
        self.assertEqual(locations(report), [])
        self.assertEqual(report["summary"]["checks"], 13)
        expected = {
            k: []
            for k in ("cases", "exact", "first", "refine", "bare", "scalar", "select", "timed")
        }
        expected.update(
            {
                k: ["cases"]
                for k in (
                    "useA",
                    "useB",
                    "useF",
                    "mixed",
                    "ordered",
                    "again",
                    "receipt",
                    "listed",
                    "onOther",
                    "forced",
                    "wrapped",
                )
            }
        )
        expected.update({k: ["first"] for k in ("attached", "useD")})
        expected.update(useC=["exact"], refined=["exact"], useE=["refine"])
        self.assertEqual(references(report), expected)

    def check(self, read):
        self.check_tactic_names(read)
        report = read(LABELS)
        self.assertEqual(report["summary"]["checks"], 7)
        self.assertEqual(locations(report), [])
        self.assertEqual(
            references(report),
            {
                "fee": [],
                "seats": [],
                "seats2": [],
                "Checkout": ["seats2"],
                "total": ["fee", "seats"],
                **{
                    name: ["seats"]
                    for name in ["seat", "seatDirect", "capacity", "raw", "returnSeat", "checkSeat"]
                },
            },
        )
        before = read(EDGE.replace("(fee := 3)", "3"))
        named = read(EDGE, baseline=before)
        real = read(EDGE.replace("(fee := 3)", "(fee := fee)"), baseline=before)
        limit = {"cohesion": 100}
        expected = [f"a{i}" for i in range(1, 10)]
        self.assertEqual(references(before), references(named))
        self.assertEqual(references(named)["total"], expected + ["seats"])
        self.assertEqual(references(real)["total"], expected + ["fee", "seats"])
        for item in [before, named, real]:
            self.assertEqual(locations(item), [])
            self.assertEqual(item["summary"]["checks"], 1)
            self.assertEqual(gate(item, thresholds=limit)["passed"], item is not real)
            self.assertEqual(
                [x["line"] for x in item["findings"] if x["rule"] == "COH003"],
                [12] if item is real else [],
            )

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
