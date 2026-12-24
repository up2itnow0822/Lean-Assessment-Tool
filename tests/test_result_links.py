"""An excluded proof must not change a sibling's type, name or Boolean advice."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

BRANCHES = """structure Batch where
  count : Nat
def Batch.size (v : Batch) : Nat := v.count
def Batch.extra (v : Batch) : Batch := ⟨v.count + 1⟩
def Batch.empty : Batch := ⟨0⟩
def Batch.single : Batch := ⟨1⟩
def readEach (v : Option Batch) : Nat :=
  MATCHmatch v with
  | some b =>
    ARMb.size
  | none => 0
def readOther (v : Option Batch) : Nat :=
  match v with
  | some b => b.size
  | none =>
    ARM0
def plusOne : Option Batch → Nat
  | .some b =>
    ARMb.extra.size
  | .none => 1
def choose (test : Bool) : Batch :=
  MATCHif test then
    ARM.empty
  else .single
def swap (test : Bool) : Batch :=
  if test then .single
  else
    ARM.empty
def fresh : Batch :=
  MATCH.single
def invert (v : Bool) : Bool :=
  MATCHif v then .false else .true
def inverse (v : Bool) : Bool :=
  MATCHbif v then .false else .true
def reuse (v : Bool) : Bool :=
  MATCHif v then .true else .false
def later (v : Bool) : Bool :=
  if v then
    ARM.false
  else
    ARM.true
#guard readEach (some ⟨3⟩) == 3
#guard readOther (some ⟨3⟩) == 3
#guard readOther none == 0
#guard plusOne (some ⟨4⟩) == 5
#guard (choose true).count == 0
#guard (choose false).count == 1
#guard (swap true).count == 1
#guard (swap false).count == 0
#guard fresh.count == 1
#guard invert false
#guard inverse false
#guard reuse true
#guard later false
"""


def variants():
    yield BRANCHES.replace("MATCH", "").replace("ARM", "")
    for proof in ("have _ok : True := by trivial", "let _ok := (show True from trivial)"):
        yield BRANCHES.replace("MATCH", proof + "\n  ").replace("ARM", proof + "\n    ")
    yield BRANCHES.replace("MATCH", "have _ok : True := by { trivial }; ").replace(
        "ARM", "have _ok : True := True.intro; "
    )


class ResultLinks(unittest.TestCase):
    def compare(self, reader):
        expected = {
            "readEach": ["Batch", "Batch.size"],
            "readOther": ["Batch", "Batch.size"],
            "plusOne": ["Batch", "Batch.extra", "Batch.size"],
            "choose": ["Batch", "Batch.empty", "Batch.single"],
            "swap": ["Batch", "Batch.empty", "Batch.single"],
            "fresh": ["Batch", "Batch.single"],
        }
        for index, source in enumerate(variants()):
            with self.subTest(index=index):
                report = reader(source)
                self.assertFalse(report["summary"].get("unconfirmed_checks"))
                self.assertFalse([d for d in report["findings"] if d["severity"] == "error"])
                rows = report["files"][0]["declarations"]
                self.assertEqual(
                    {r["name"]: r["references"] for r in rows if r["name"] in expected}, expected
                )
                self.assertEqual(
                    sorted(
                        (d["declaration"], d["rule"])
                        for d in report["findings"]
                        if d["rule"] in {"CON001", "CON007"}
                    ),
                    [
                        ("inverse", "CON007"),
                        ("invert", "CON007"),
                        ("later", "CON007"),
                        ("reuse", "CON001"),
                    ],
                )

    def test_source(self):
        self.compare(lambda text: assess({"Batches.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.compare(evaluate)
