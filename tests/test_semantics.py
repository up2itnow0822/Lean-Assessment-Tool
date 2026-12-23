"""Tests exercise the actual Lean elaborator, not simulated diagnostics."""

import shutil
import unittest

from lean_assess.compiler import elaborate
from lean_assess.engine import assess_programs
from lean_assess.model import Source
from lean_assess.policy import Policy
from lean_assess.proofs import project


def trusted(text: str) -> dict:
    src = Source("Input.lean", text)
    program = project(src, elaborate(src))
    return assess_programs([program], Policy())


@unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
class SemanticTests(unittest.TestCase):
    def test_compiler_diagnostics_and_semantic_filter(self):
        r = trusted("""def predicate : Prop := True
def hidden : predicate := by exact 42
def h := True.intro
theorem broken : True := by exact 123
example : True := by sorry
instance : Nonempty Nat := by sorry
def answer : Nat := by exact 42
def f : Fin 5 := ⟨0, by sorry⟩
def bad : Bool := 37
def useMissing (π : Nat) : Nat := π + absent
""")
        self.assertEqual(r["summary"]["proofs_excluded"], 5)
        self.assertEqual(r["summary"]["units"], 5)
        self.assertEqual(r["mode"], "trusted")
        errors = [d for d in r["findings"] if d["severity"] == "error"]
        self.assertEqual([(d["rule"], d["line"]) for d in errors], [("COR006", 9), ("COR006", 10)])
        self.assertEqual(
            errors[1]["column"], "def useMissing (π : Nat) : Nat := π + absent".index("absent") + 1
        )
        self.assertEqual(r["files"][0]["compiler"]["unclassified"], 0)
        self.assertIn("4.38", r["files"][0]["compiler"]["version"])

    def test_unknown_import_is_an_environment_failure(self):
        with self.assertRaisesRegex(ValueError, "module header"):
            trusted("import ThisImportIsNotInTheToolchain\ndef f := 1")

    def test_program_tactics_are_computations(self):
        r = trusted("""def pair : Nat × Nat := (by exact sorry, 1)
def bounded : Fin 4 := ⟨1, by sorry⟩
def pred (n : Nat) : Prop := n = 2
def pf : pred 2 := sorry
""")
        self.assertEqual([d["line"] for d in r["findings"] if d["rule"] == "COR001"], [1])

    def test_program_linter_and_deprecation_warning(self):
        result = trusted("""@[deprecated "Use increment instead" (since := "2025-01-01")]
def older (n : Nat) : Nat := n + 1
def f (x : Nat) : Nat := older 1
""")
        diagnostics = {
            (d["rule"], d["line"]) for d in result["findings"] if d["evidence"] == "compiler"
        }
        self.assertEqual(diagnostics, {("COR007", 3), ("CLR006", 3)})
