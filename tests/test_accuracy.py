"""Avoid diagnostically plausible but semantically incorrect advice on ordinary Lean."""

import unittest

from .test_projection import names, report, rules


class AccuracyTests(unittest.TestCase):
    def test_if_let_exposes_a_different_value(self):
        code = """def unwrap (x : Option Nat) (value : Nat) : Nat :=
  if let some value := x then value else value
def isPresent (x : Option Nat) :=
  if let some _ := x then true else false
"""
        self.assertNotIn("CON005", rules(code))
        self.assertNotIn("CON001", rules(code))

    def test_nontrivial_bodies(self):
        self.assertNotIn("CON006", rules("def f (n : Nat) := id n + 1"))
        self.assertNotIn("CON002", rules("def f (n : Nat) := let x := n+1; let y := x+1; x"))
        self.assertIn("CON002", rules("def f (n : Nat) := let x := n+1; x"))

    def test_directives_with_prefixes(self):
        code = """def pair : Nat := 0
@[inherit_doc] infix:55 " +! " => Nat.add
def next (n : Nat) : Nat := n +! 1
"""
        self.assertEqual(names(code), ["pair", "<infix>", "next"])
        self.assertNotIn("FMT004", rules(code))

    def test_program_alias_after_a_let(self):
        code = """def fact (n : Nat) : Nat := n+1
def f (n : Nat) : Nat :=
  let m := n+1
  fact m
"""
        r = report(code)
        self.assertEqual(r["summary"]["proofs_excluded"], 0)
        self.assertEqual(r["files"][0]["cohesion"]["links"], 1)

    def test_local_binders_are_not_file_dependencies(self):
        code = """def value : Nat := 1
def inc (value : Nat) : Nat := value + 1
def funForm : Nat → Nat := fun value => value + 1
def localForm (n : Nat) : Nat := let value := n + 1; value
def usesGlobal : Nat := value + 1
"""
        rows = report(code)["files"][0]["declarations"]
        self.assertEqual([row["references"] for row in rows], [[], [], [], [], ["value"]])

    def test_only_resolve_visible_namespace_references(self):
        code = """namespace Left
def n : Nat := 1
def g : Nat := n + 2
end Left
namespace Right
def f (x : Nat) : Nat := x
def h (n : Nat) : Nat := Left.n + n
end Right
"""
        rows = report(code)["files"][0]["declarations"]
        self.assertEqual([row["references"] for row in rows], [[], ["Left.n"], [], ["Left.n"]])

    def test_ascii_relations_and_explicit_proof_arguments(self):
        code = """def p : 1 <= 2 := sorry
def q : 2 >= 1 := sorry
def upper : Fin 3 := Fin.mk 1 sorry
def upper2 : Fin 3 := .mk 1 sorry
def upper3 : { n : Nat // n < 3 } := Subtype.mk 1 sorry
def getAt (xs : List Nat) (i : Nat) : Nat := xs[i]'sorry
def getAt2 (xs : List Nat) (i : Nat) : Nat := xs[i]'(by sorry)
def twoHoles : Fin 3 := Fin.mk (by exact sorry) sorry
"""
        r = report(code)
        self.assertEqual(r["summary"]["proofs_excluded"], 2)
        self.assertEqual([d["line"] for d in r["findings"] if d["severity"] == "error"], [8])

    def test_standard_proposition_index_and_shadowing(self):
        code = """instance : LawfulSingleton α β := by sorry
instance : LawfulBEq Label := by sorry
namespace Local
structure LawfulSingleton where
  x : Nat
def data : LawfulSingleton := sorry
end Local
def proof : _root_.LawfulSingleton α β := sorry
"""
        self.assertEqual(names(code), ["Local.LawfulSingleton", "Local.data"])
        self.assertEqual(rules(code).count("COR001"), 1)
