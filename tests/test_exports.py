"""Lean's export command creates aliases, leaving access to the target unchanged."""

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
namespace Fields
public def Ready : Prop := True
public abbrev Amount := Nat
public protected def Protected : Prop := True
public theorem good : True := trivial
public def initial : Nat := 4
end Fields
"""
FORMS = """module
public import Facts
namespace Exposed
export Fields (Ready Amount good initial Protected)
end Exposed
"""
CART = """module
import Forms
def check : Exposed.Ready := sorry
def status : Exposed.Protected := sorry
def cost : Exposed.Amount := sorry
def verified := @Exposed.good
abbrev accepted := verified
def regular := @Exposed.initial
def withheld (verified : Nat) := verified
"""
SCOPES = """module
public import Facts
namespace Fields.Catalog
public abbrev Fee := Nat
end Catalog
public def auth : Ready := sorry
namespace Catalog
public def values : Fee := sorry
end Fields.Catalog
namespace Prices.«R.C».Input
public def Price : Prop := True
end Input
public def field : Nat := sorry
end Prices.«R.C»
def outer : Nat := sorry
"""
LEDGER = """namespace Book
protected theorem approved (n : Nat) : n = n := rfl
protected abbrev witness := @Book.approved
def checked := @Book.witness
def amount := 42
def payment := @Book.amount
def newPrice (witness : Nat) := witness
def recheck (checked : Nat) := checked
end Book
"""
PROJECT = {"Facts.lean": FACTS, "Forms.lean": FORMS, "Cart.lean": CART}
CHAIN = """def Quantity : Prop := True
namespace Warehouse.Stock
def Available : Prop := True
abbrev Quantity := Nat
theorem reserved : True := trivial
end Warehouse.Stock
namespace Counter
open Warehouse
export Stock (Available Quantity reserved)
end Counter
namespace Basket
export Counter (Available Quantity reserved)
def amount : Quantity := sorry
end Basket
def accepted : Basket.Available := by
  have proofDetail : True := trivial
  exact proofDetail
def evidence := @Basket.reserved
#check (show Nat from Basket.amount)
"""
ROOT = """def Volume : Prop := True
abbrev Verified := Nat
namespace Packing
abbrev Volume := Nat
def Verified : Prop := True
def _root_.Boxes.volume : Volume := sorry
def _root_.confirmed : Verified := sorry
#check (show Nat from Boxes.volume)
#check (show Packing.Verified from confirmed)
end Packing
"""
SHADOW = """class Labeled (α : Type) where
  tag : α
  certified : tag = tag
instance Shelf.Labeled : Labeled Nat := ⟨1, sorry⟩
instance Cart.Labeled : Labeled Nat := { tag := sorry, certified := sorry }
"""


def programs(r, path):
    return {d["name"] for f in r["files"] if f["path"] == path for d in f["declarations"]}


class ExportTests(unittest.TestCase):
    def test_qualified_declaration_does_not_hide_its_own_type(self):
        result = assess({"Cart.lean": SHADOW})
        self.assertEqual(errors(result), [("COR001", "Cart.Labeled")])
        self.assertEqual(result["summary"]["embedded_excluded"], 2)

    def test_root_names_keep_lexical_resolution(self):
        result = assess({"Cart.lean": ROOT})
        self.assertEqual(errors(result), [("COR001", "Boxes.volume")])
        self.assertNotIn("confirmed", programs(result, "Cart.lean"))

    def test_relative_exports_and_alias_chains_resolve_to_actual_targets(self):
        report = assess({"Cart.lean": CHAIN})
        self.assertEqual(errors(report), [("COR001", "Basket.amount")])
        self.assertFalse({"accepted", "evidence"} & programs(report, "Cart.lean"))
        revised = assess(
            {"Cart.lean": CHAIN.replace("exact proofDetail", "exact proofDetail   ")},
            baseline=report,
        )
        self.assertEqual(report["score"], revised["score"])
        self.assertNotIn("proofDetail", json.dumps(revised))
        self.assertFalse(revised["comparison"]["new"] or revised["comparison"]["resolved"])

    def test_forwarded_alias_keeps_the_original_visibility_boundary(self):
        gateway = "module\npublic import Forms\nnamespace Page\nexport Exposed (Ready Amount good)\nend Page"
        use = "module import Page\ndef ok : Page.Ready := sorry\ndef price : Page.Amount := sorry\ndef proofValue := @Page.good"
        files = PROJECT | {"Page.lean": gateway, "Cart.lean": use}
        seen = assess(files)
        self.assertEqual(programs(seen, "Cart.lean"), {"price"})
        hidden = assess(files | {"Page.lean": gateway.replace("public import", "import")})
        self.assertEqual(programs(hidden, "Cart.lean"), {"price", "ok", "proofValue"})

    def test_reexported_predicates_and_aliases_leave_programs_visible(self):
        r = assess(PROJECT)
        self.assertEqual(errors(r), [("COR001", "cost")])
        self.assertEqual(programs(r, "Cart.lean"), {"cost", "regular", "withheld"})
        revised = assess(
            PROJECT | {"Cart.lean": CART.replace("sorry\ndef status", "by sorry\ndef status")},
            baseline=r,
        )
        self.assertEqual(r["score"], revised["score"])
        self.assertFalse(revised["comparison"]["new"] or revised["comparison"]["resolved"])

    def test_alias_requires_a_visible_actual_definition(self):
        inside = FORMS.replace("public import Facts", "import Facts")
        use = "module import Forms\ndef item : Exposed.Ready := sorry"
        hidden = assess(PROJECT | {"Forms.lean": inside, "Cart.lean": use})
        self.assertEqual(errors(hidden), [("COR001", "item")])
        linked = assess(
            PROJECT
            | {
                "Forms.lean": inside,
                "Cart.lean": use.replace("import Forms", "import Forms import Facts"),
            }
        )
        self.assertEqual(errors(linked), [])

    def test_closing_one_component_leaves_its_parent_open(self):
        r = assess({"Facts.lean": FACTS, "Scopes.lean": SCOPES})
        self.assertEqual(
            errors(r),
            [("COR001", name) for name in ("Fields.Catalog.values", "Prices.«R.C».field", "outer")],
        )
        self.assertEqual(r["summary"]["proofs_excluded"], 2)

    def test_ambiguous_alias_cannot_hide_data(self):
        clash = """namespace A
def Charge : Prop := True
end A
namespace B
abbrev Charge := Nat
end B
export A (Charge)
export B (Charge)
def payment : Charge := sorry
"""
        self.assertEqual(errors(assess({"Conflicting.lean": clash})), [("COR001", "payment")])

    def test_evidence_aliases_and_data_aliases(self):
        r = assess({"Ledger.lean": LEDGER})
        self.assertEqual(
            programs(r, "Ledger.lean"),
            {"Book.amount", "Book.payment", "Book.newPrice", "Book.recheck"},
        )
        self.assertEqual(r["summary"]["proofs_excluded"], 3)

    @unittest.skipUnless(shutil.which("lean"), "Build the trusted miniature project")
    def test_lean_confirms_names_and_program_membership(self):
        with tempfile.TemporaryDirectory() as wd:
            env = {
                **os.environ,
                "LEAN_PATH": wd,
                "PYTHONPATH": str(Path(__file__).resolve().parents[1]),
            }
            for name, text in [("Facts", FACTS), ("Forms", FORMS)]:
                Path(wd, name + ".lean").write_text(text, encoding="utf-8")
                p = subprocess.run(
                    ["lean", "-o", name + ".olean", name + ".lean"],
                    cwd=wd,
                    env=env,
                    text=True,
                    capture_output=True,
                    timeout=60,
                )
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            for text in (CART, SCOPES, LEDGER, ROOT, CHAIN, SHADOW):
                with self.subTest(text=text):
                    Path(wd, "Cart.lean").write_text(text, encoding="utf-8")
                    p = subprocess.run(
                        ["lean", "Cart.lean"],
                        cwd=wd,
                        env=env,
                        text=True,
                        capture_output=True,
                        timeout=60,
                    )
                    self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                    run = subprocess.run(
                        [
                            sys.executable,
                            "-m",
                            "lean_assess",
                            "--trusted-lean",
                            "Cart.lean",
                            "-f",
                            "json",
                        ],
                        cwd=wd,
                        env=env,
                        text=True,
                        capture_output=True,
                        timeout=90,
                        check=True,
                    )
                    reference = json.loads(run.stdout)
                    source = assess(PROJECT | {"Cart.lean": text})
                    self.assertEqual(errors(source), errors(reference))
                    self.assertEqual(
                        programs(source, "Cart.lean"), programs(reference, "Cart.lean")
                    )
