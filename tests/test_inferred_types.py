"""Agreement with Lean on implicit record sorts, dot notation and Trans."""

import json
import shutil
import subprocess
import unittest

from lean_assess.engine import assess

from .test_cli import cli
from .test_coursework import holes

CLAIMS = """class ValidGroup (n : Nat) where
  same (i : Nat) : i + n = i + n
  valid : 0 ≤ n
structure Complete (n : Nat) where
  proof : n = n
class Capacity (n : Nat) : Type where
  correct : n = n
structure Message (n : Nat) where
  data : String
  valid : n = n

instance : ValidGroup 2 := by sorry
example : Complete 4 := by sorry
example : Capacity 4 := by sorry
example : Message 4 := by sorry
def validated : Trans (· = · : Nat → Nat → Prop) (· = ·) (· = ·) := sorry
def withPayload : Trans (· = · : Nat → Nat → Prop) (· = ·) (fun _ _ => Nat) := sorry
def byName : Trans (α := Nat) Eq Eq Eq := sorry

structure Item where
  count : Nat
def Item.active (i : Item) : Bool := i.count == 1
def Item.Choice (i : Item) : Type := Fin i.count
example (i : Item) : i.active → i.active := by sorry
example (i : Item) : i.Choice := by sorry
section
variable (i : Item)
example : i.active := sorry
def dataValue : i.Choice := sorry
end
"""
EXCLUDED = [[1, 3], [4, 5], [12, 12], [13, 13], [16, 16], [18, 18], [24, 24], [28, 28]]
DATA_LINES = [14, 15, 17, 25, 29]


def expected_holes():
    lines = CLAIMS.splitlines()
    return [(i, lines[i - 1].index("sorry") + 1) for i in DATA_LINES]


NAMED_CONSTRUCTORS = """structure Details where
  private mk ::
    label : String
    active : Bool
structure Receipt where
  create ::
    quantity : Nat
    verified : quantity = quantity
structure Law where
  make ::
    property : True
def item : Details := sorry
def sold : Receipt := ⟨sorry, by sorry⟩
def established : Law := sorry
"""


class InferredTypes(unittest.TestCase):
    def test_named_constructor_does_not_join_fields(self):
        source = assess({"Private.lean": NAMED_CONSTRUCTORS})
        self.assertEqual(source["files"][0]["proof_ranges"], [[9, 11], [14, 14]])
        self.assertEqual(holes(source), [(12, 23), (13, 24)])

    @unittest.skipUnless(shutil.which("lean"), "Lean required for the semantic comparison")
    def test_named_constructor_data_and_proofs_with_the_compiler(self):
        check = subprocess.run(
            ["lean", "--stdin"],
            input=NAMED_CONSTRUCTORS,
            text=True,
            capture_output=True,
            check=False,
            timeout=45,
        )
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        result = cli("-", "-f", "json", "--trusted-lean", text=NAMED_CONSTRUCTORS)
        self.assertEqual(result.returncode, 0, result.stderr)
        r = json.loads(result.stdout)
        self.assertEqual(r["files"][0]["proof_ranges"], [[9, 11], [14, 14]])
        self.assertEqual(holes(r), [(12, 23), (13, 24)])

    def test_data_holes_beside_inferred_proof_types(self):
        r = assess({"Examples.lean": CLAIMS})
        self.assertEqual(r["files"][0]["proof_ranges"], EXCLUDED)
        self.assertEqual(holes(r), expected_holes())

    def test_proof_only_records_preserve_scores_and_gates(self):
        clean = assess({"Examples.lean": CLAIMS})
        lines = CLAIMS.splitlines()
        for start, end in EXCLUDED:
            if start == end:
                lines[start - 1] = lines[start - 1].replace(
                    "sorry", "by have skipTag : True := trivial; exact sorry"
                )
        variant = assess({"Examples.lean": "\n".join(lines)}, baseline=clean)
        self.assertEqual(clean["score"], variant["score"])
        self.assertEqual(clean["summary"], variant["summary"])
        self.assertEqual(variant["comparison"]["new"], 0)
        self.assertEqual(variant["comparison"]["resolved"], 0)
        self.assertNotIn("skipTag", json.dumps(variant))

    def test_known_fields_and_unknown_sort(self):
        data = """structure ZeroFields where
class Ratio (m n : Nat) where
  ratio : Nat
  evidence : n ≤ m
structure Evidence : Type where
  proof : True
structure Property where
  check : Nat → Prop
structure Needs where
  content : MissingType
def first : ZeroFields := sorry
def second : Ratio 3 2 := sorry
def third : Evidence := sorry
def fourth : Property := sorry
def fifth : Needs := sorry
"""
        report = assess({"Members.lean": data})
        self.assertFalse(report["files"][0]["proof_ranges"])
        self.assertEqual([line for line, _ in holes(report)], list(range(11, 16)))

    def test_user_defined_trans_is_distinct(self):
        sample = """namespace Model
abbrev Trans (_ _ _ : Nat) := Nat
def coordinate : Trans 1 2 3 := sorry
def label : _root_.Trans (α := Nat) Eq Eq Eq := sorry
end Model
"""
        report = assess({"Coordinates.lean": sample})
        self.assertEqual([line for line, _ in holes(report)], [3])
        self.assertEqual(report["files"][0]["proof_ranges"], [[4, 4]])

    def test_direct_import_and_method_scope(self):
        models = """namespace Library
class Certified (n : Nat) where
  correct : n = n
structure Invoice where
  count : Nat
def Invoice.hasItems (s : Invoice) : Bool := s.count != 0
def Invoice.Slot (s : Invoice) : Type := Fin s.count
end Library
"""
        client = """import Model
instance : Library.Certified 0 := sorry
example (i : Library.Invoice) : i.hasItems := sorry
def remaining (i : Library.Invoice) : i.Slot := sorry
"""
        r = assess({"Model.lean": models, "Client.lean": client})
        self.assertEqual(r["summary"]["proofs_excluded"], 3)
        self.assertEqual([line for line, _ in holes(r)], [4])

    @unittest.skipUnless(shutil.which("lean"), "Lean required for the semantic comparison")
    def test_the_same_ranges_and_real_holes_with_the_compiler(self):
        check = subprocess.run(
            ["lean", "--stdin"],
            input=CLAIMS,
            text=True,
            capture_output=True,
            check=False,
            timeout=45,
        )
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        result = cli("-", "-f", "json", "--trusted-lean", text=CLAIMS)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["files"][0]["proof_ranges"], EXCLUDED)
        self.assertEqual(holes(report), expected_holes())
        self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))
