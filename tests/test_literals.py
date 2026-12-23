"""Spot conflicts under standard instances without treating source heuristics as typing."""

import shutil
import unittest

from .test_projection import report
from .test_semantics import trusted


def conflicts(code: str) -> list[dict]:
    return [item for item in report(code)["findings"] if item["rule"] == "COR010"]


class LiteralTests(unittest.TestCase):
    def test_primitive_results_and_locations(self):
        code = """def count : Nat := false
def title : String := Bool.true
def active : Bool := "secret label"
abbrev marker : Char := r##"-"##
def label : Option String := "pending"
def mode : Bool := 1
def α (n : Nat) : (Int) := ('b')
example : Nat := by exact (-5)
opaque size : UInt64 := 12.5
def changed : Bool := ()
"""
        issues = conflicts(code)
        self.assertEqual([i["line"] for i in issues], [1, 2, 3, 4, 6, 7, 8, 9, 10])
        self.assertEqual(issues[5]["column"], code.splitlines()[6].index("'b'") + 1)
        self.assertIn("Char", issues[5]["message"])
        self.assertIn("Int", issues[5]["message"])
        self.assertNotIn("secret label", str(issues))
        self.assertTrue(all(i["confidence"] == "medium" for i in issues))
        self.assertTrue(all(i["severity"] == "warning" for i in issues))
        self.assertTrue(all(i["evidence"] == "source" for i in issues))

    def test_standard_instances_and_unresolved_types(self):
        self.assertEqual(
            conflicts("""def count : Nat := 77
def hex : USize := 0xFA
def bits : Int32 := 0b11
def wrapped : UInt8 := -1
def ratio : Rat := 1.5
def temperature : Float32 := -1.25
def bracket : Char := ')'
def text : String := r"1"
def flag : Bool := Bool.true
def optionalLabel : Option String := "x"
def point : Unit := ()
def derived : Nat := if false then 0 else 1
def ascribed : Int := (5 : Nat)
def bare := 1
def abstractValue : TheType := true
def generic : Fin 4 := 1
def fn : Bool → Nat := fun _ => 1
"""),
            [],
        )

    def test_known_rebindings_and_local_instance_types(self):
        code = """instance : Coe Bool Nat where
  coe x := if x then 1 else 0
def converted : Nat := true
instance : OfNat Bool 1 where
  ofNat := true
def switched : Bool := 1
def numeric (true : String) : String := true
def through [OfNat String 1] : String := 1
namespace Local
abbrev Char := Nat
def custom : Char := 1
end Local
def unrelated : UInt32 := "x"
"""
        self.assertEqual([i["declaration"] for i in conflicts(code)], ["unrelated"])
        self.assertEqual(conflicts("variable (false : Nat)\ndef shadow : Nat := false"), [])

    def test_section_boundaries_and_aliases(self):
        code = """def oneCount : Nat := false
section
variable (false : Nat)
def twoCount : Nat := false
end
def threeCount : Nat := false
namespace Local
abbrev String := Nat
def inside : String := 1
end Local
def againOutside : String := 2
namespace Local
def insideAgain : String := 1
end Local
section
local instance : OfNat Bool 4 where ofNat := true
def localValue : Bool := 4
end
def finalValue : Bool := 4
"""
        self.assertEqual([i["line"] for i in conflicts(code)], [1, 6, 11, 19])

    def test_ascribed_tactics_and_projected_parentheses(self):
        code = """example : Nat := (by exact 0 : Nat)
example : Nat := ((by exact 0 : Nat))
example : Nat := (0 : Nat)
def data : Nat := (by exact sorry)
def ascribed : Nat := id (by exact sorry : Nat)
def bounded : Fin 2 := ⟨0, (by sorry)⟩
def incorrect : Nat := (by exact false : Nat)
def nested : Nat := by exact (by exact 1)
"""
        items = [i for i in report(code)["findings"] if i["dimension"] == "correctness"]
        self.assertEqual(
            [(i["line"], i["rule"]) for i in items], [(4, "COR001"), (5, "COR001"), (7, "COR010")]
        )
        self.assertEqual(conflicts("def x : Nat := by exact (by exact 1)"), [])

    def test_externally_grouped_ascriptions(self):
        code = """def groupedData : Nat := ((by exact sorry) : Nat)
def nestedGrouped : Nat := id ((by exact sorry) : Nat)
def nestedExact : Nat := by exact (by exact sorry)
def annotated : Nat := ((by exact false) : Nat)
def exactData : Nat := by exact (by exact false)
def ascribed : Nat := ((false) : Nat)
def withProof : Fin 2 := ⟨0, ((by sorry) : 0 < 2)⟩
"""
        rows = [i for i in report(code)["findings"] if i["dimension"] == "correctness"]
        self.assertEqual(
            [(i["line"], i["rule"]) for i in rows],
            [
                (1, "COR001"),
                (2, "COR001"),
                (3, "COR001"),
                (4, "COR010"),
                (5, "COR010"),
                (6, "COR010"),
            ],
        )

    def test_scoped_instance_expires_and_can_be_reopened(self):
        code = """namespace Flags
scoped instance : OfNat Bool 3 where ofNat := true
def inside : Bool := 3
end Flags
def outside : Bool := 3
section
open scoped Flags
def reactivated : Bool := 3
end
def outsideAgain : Bool := 3
"""
        self.assertEqual([i["line"] for i in conflicts(code)], [5, 10])

    def test_defaults_activation_and_conversion_direction(self):
        code = """def countWeight (true := 3) : Nat := true
def chooseLabel (false := "name") : String := false
@[instance_reducible] def alternate : OfNat Bool 2 where ofNat := true
section
attribute [local instance] alternate
def accepted : Bool := 2
end
def rejected : Bool := 2
section
local instance : Coe Bool Nat where
  coe b := if b then 1 else 0
def forward : Nat := true
def unrelated : Nat := "text"
def reverse : Bool := 5
def unrelated2 : Bool := "text"
end
def outside : Nat := true
"""
        self.assertEqual([i["line"] for i in conflicts(code)], [8, 13, 14, 15, 17])

    def test_decimal_point_ends_the_value_before_the_next_command(self):
        result = report("#eval 31.\n#eval 31.0\n#eval 123.\n#eval 123.E+3")
        self.assertEqual(
            [i["line"] for i in result["findings"] if i["rule"] == "SEC005"], [1, 2, 3, 4]
        )
        self.assertEqual(result["summary"]["units"], 4)

    def test_root_names_and_numeric_spellings(self):
        code = """def a : _root_.Nat := false
def b : Nat := _root_.Bool.false
def c : String := _root_.Bool.true
def d : _root_.Bool := 5
def sci : Nat := 1.5e2
def sci2 : Nat := 1e3
def oct : String := 0o17
def frac : Bool := 1.23_45
def ok : Int := 0xFE
def ok2 : Rat := 3.2E-2
"""
        self.assertEqual([i["line"] for i in conflicts(code)], list(range(1, 9)))

    def test_grouped_values_in_defaults_and_pairs(self):
        code = """def fromLocal : Nat := (by
  let n : Nat := (by exact sorry)
  exact n)
def defaultValue (n : Nat := (by exact sorry)) : Nat := n
def pair : Nat × Nat := ((by exact sorry), (by exact sorry))
def sample : Nat := (by
  have h : True := (by sorry)
  exact 3)
"""
        result = report(code)
        self.assertEqual(
            [i["line"] for i in result["findings"] if i["rule"] == "COR001"], [2, 4, 5, 5]
        )
        self.assertFalse(conflicts(code))

    def test_erased_proofs_cannot_add_or_suppress_warnings(self):
        base = "def broken : Bool := 42\n"
        r = report(base)
        for term in ("by sorry", "by have h : Bool := 0\n   trivial", "by exact 1"):
            variant = report(base + "theorem ignore : True := " + term)
            self.assertEqual(variant["findings"], r["findings"])
            self.assertEqual(variant["score"], r["score"])
        self.assertEqual(conflicts("example : 1 = 1 := by exact false"), [])

    @unittest.skipUnless(shutil.which("lean"), "Compiler bridge is optional")
    def test_trusted_compiler_evidence_takes_precedence(self):
        code = """theorem hidden : True := by exact 3
def broken : Nat := false
def optionalLabel : Option String := "pending"
def wrapped : UInt8 := -1
"""
        rows = trusted(code)["findings"]
        self.assertEqual(
            [(i["rule"], i["line"]) for i in rows if i["dimension"] == "correctness"],
            [("COR006", 2)],
        )
