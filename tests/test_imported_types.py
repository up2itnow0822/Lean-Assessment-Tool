"""Verify that project scans preserve aliases, coercions and proof fields."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from lean_assess.engine import assess
from tests.test_import_visibility import errors

FACTS = """module
public section
def HasPermit (n : Nat) : Prop := n = n
def Fees (n : Nat) : Type := Fin (n+1)
structure Order where
  cents : Nat
def Order.audit : Order → List Nat := fun o => [o.cents]
end
"""
MODEL = """module
public import Facts
public section
abbrev Approved (n : Nat) := HasPermit n
abbrev Price (n : Nat) := Fees n
structure Law where
  ok : Approved 3
structure Item where
  amount : Price 3
  law : Law
structure Matches (a b : Order) where
  same : a.audit.Perm b.audit
end
"""
USE = """module
import Model
def signed : Approved 3 := sorry
def amount : Price 3 := sorry
def cleared : Law := sorry
def checked (a b : Order) : Matches a b := sorry
def shipment : Item where
  amount := sorry
  law := {
    ok := sorry
  }
def spare : Nat := sorry
"""
PROJECT = {"Use.lean": USE, "Facts.lean": FACTS, "Model.lean": MODEL}
EXPECTED = [("COR001", name) for name in ("amount", "shipment", "spare")]

RELATION = """universe a b c u v w
class Chain {A : Sort a} {B : Sort b} {C : Sort c}
    (r : A → B → Sort u) (s : B → C → Sort v) (t : outParam (A → C → Sort w))
    : Sort (imax a b c u v w) where
  compose : r x y → s y z → t x z
"""
APPLY = """import Relation
def proof : Chain (A := Nat) Eq Eq Eq := sorry
def direct : @Chain Nat Nat Nat Eq Eq Eq := sorry
def data : Chain (A := Nat) Eq Eq (fun _ _ => Nat) := sorry
def named : Chain (t := Eq) (A := Nat) Eq Eq := sorry
"""

NESTED = """structure Checked where
  ok : True
structure Parcel where
  law : Checked
  cost : Nat
def post : Parcel where
  law := {
    ok := sorry
  }
  cost := sorry
def deliver : Parcel where
  law := ⟨
    sorry
  ⟩
  cost := sorry
"""


class ImportedTypes(unittest.TestCase):
    def test_alias_and_record_information_flows_over_two_edges(self):
        report = assess(PROJECT)
        self.assertEqual(errors(report), EXPECTED)
        self.assertEqual(report["summary"]["proofs_excluded"], 5)
        self.assertEqual(report["modules"]["local_edges"], 2)
        self.assertEqual(assess(dict(reversed(PROJECT.items()))), report)

    def test_project_order_and_proof_only_changes_keep_the_same_gates(self):
        clean = assess(PROJECT)
        edit = USE.replace("ok := sorry", "ok := by have skipProof : True := trivial; exact sorry")
        revised = assess(PROJECT | {"Use.lean": edit}, baseline=clean)
        self.assertEqual(errors(revised), EXPECTED)
        self.assertEqual(revised["score"], clean["score"])
        self.assertNotIn("skipProof", json.dumps(revised))
        self.assertEqual(revised["comparison"]["new"], 0)
        self.assertEqual(revised["comparison"]["resolved"], 0)

    def test_delimiters_belong_to_their_evidence_fields(self):
        r = assess({"Main.lean": NESTED})
        self.assertEqual(errors(r), [("COR001", "post"), ("COR001", "deliver")])
        self.assertEqual([f["line"] for f in r["findings"] if f["rule"] == "COR001"], [10, 15])

    def test_imax_target_can_be_either_proof_or_data(self):
        r = assess({"Relation.lean": RELATION, "Use.lean": APPLY})
        self.assertEqual(errors(r), [("COR001", "data")])
        self.assertEqual(r["summary"]["proofs_excluded"], 3)

    def test_other_declarations_can_shadow_standard_names(self):
        definitions = """namespace Shop
abbrev Bool := Nat
abbrev Trans (_ _ _ : Nat) := Nat
def next : Bool := 3
end Shop"""
        r = assess(
            {
                "Model.lean": definitions,
                "Scope.lean": "import Model\nnamespace Shop\ndef fee : Bool := sorry\ndef size : Trans 1 2 3 := sorry\nend Shop",
            }
        )
        self.assertEqual(errors(r), [("COR001", "Shop.fee"), ("COR001", "Shop.size")])

    @unittest.skipUnless(shutil.which("lean"), "The test builds trusted reference modules")
    def test_reference_project_behavior(self):
        with tempfile.TemporaryDirectory() as wd:
            env = {
                **os.environ,
                "LEAN_PATH": wd,
                "PYTHONPATH": str(Path(__file__).resolve().parents[1]),
            }
            for label, text in [("Facts", FACTS), ("Model", MODEL), ("Relation", RELATION)]:
                Path(wd, label + ".lean").write_text(text, encoding="utf-8")
                proc = subprocess.run(
                    ["lean", "-o", label + ".olean", label + ".lean"],
                    cwd=wd,
                    env=env,
                    text=True,
                    capture_output=True,
                    timeout=60,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            for text, expected in [
                (USE, EXPECTED),
                (APPLY, [("COR001", "data")]),
                (NESTED, [("COR001", "post"), ("COR001", "deliver")]),
            ]:
                with self.subTest(source=text):
                    Path(wd, "Use.lean").write_text(text, encoding="utf-8")
                    run = subprocess.run(
                        [
                            sys.executable,
                            "-m",
                            "lean_assess",
                            "--trusted-lean",
                            "Use.lean",
                            "-f",
                            "json",
                        ],
                        cwd=wd,
                        env=env,
                        text=True,
                        capture_output=True,
                        timeout=90,
                    )
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(errors(json.loads(run.stdout)), expected)
