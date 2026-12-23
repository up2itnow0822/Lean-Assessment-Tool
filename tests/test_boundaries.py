"""Adversarial pairs from independent review. Each pair differs only in proof content."""

from __future__ import annotations

import shutil
import unittest

from lean_assess.engine import assess, assess_programs
from lean_assess.model import Source
from lean_assess.policy import Policy
from lean_assess.proofs import project
from lean_assess.scoring import gate

from .test_projection import names, report, rules
from .test_semantics import trusted

MIXED = """def viaHave : Nat :=
  have y := by exact (sorry : Nat)
  y
def viaRefine : Fin 3 := by
  refine ⟨1, ?_⟩
  sorry
def refFail : Fin 3 := by
  refine ⟨1, ?_⟩
  done
def sufData : Nat := by
  suffices True by exact sorry
  trivial
def sufProof : Nat := by
  suffices True by exact 5
  sorry
def defaulted (x : Nat := sorry) : Nat := x
def dataLet : Nat :=
  let y : Nat := by exact sorry
  y
def bounded : Fin 3 := ⟨1, sorry⟩
def dataBy : Nat := by
  exact sorry
def withDefault (x : Nat) (_ : x = x := by sorry) : Nat := x
def pair : Nat × Nat := (by exact sorry, 1)
def boundedData : Fin 4 := ⟨by exact sorry, by sorry⟩
"""

ALIASES = """def fact (n : Nat) : Nat := n + 1
def twice (n : Nat) : Nat :=
  fact (fact n)
def lemma : Nat := 1
def field : Nat := lemma
"""


def holes(result: dict) -> list[tuple[str, int]]:
    return [(d["rule"], d["line"]) for d in result["findings"] if d["severity"] == "error"]


class Boundaries(unittest.TestCase):
    def test_source_shape(self):
        code = """def h : (1 = 1) := sorry
def f : ∀ n : Nat, Nat := fun _ => sorry
def g : ∀ n : Nat, (n = n) := fun _ => sorry
def k : (True → (Nat → Nat)) := sorry
def q : (∀ x : Nat, x = x) := sorry
def pred : Nat → Prop := fun _ => True
def check : pred 1 := sorry
def h2 := by exact True.intro
"""
        self.assertEqual(names(code), ["f", "k", "pred"])
        self.assertEqual(rules(code).count("COR001"), 2)

    def test_namespace_and_variable_scope(self):
        code = """namespace A
namespace B
def P : Prop := True
def t : P := sorry
end A.B
namespace C
def P := Nat
def f : P := sorry
end C
def h : A.B.P := sorry
section
variable (T : Prop)
def h2 : T := sorry
end
def T := Nat
def k : T := sorry
"""
        self.assertEqual(names(code), ["A.B.P", "C.P", "C.f", "T", "k"])
        self.assertEqual(rules(code).count("COR001"), 2)

    def test_aliases_are_not_reserved(self):
        self.assertEqual(names(ALIASES), ["fact", "twice", "lemma", "field"])
        self.assertNotIn("COR005", rules(ALIASES))
        self.assertEqual(names("namespace N\n  lemma h : True := sorry\nend N"), [])

    def assert_mixed(self, result):
        self.assertEqual(holes(result), [("COR001", i) for i in [2, 11, 16, 18, 22, 24, 25]])

    def test_mixed_roles(self):
        self.assert_mixed(report(MIXED))

    def assert_reflow(self, trusted_lean):
        policy = Policy(declaration_lines=1)

        def analyze(proof, baseline=None):
            src = Source("Input.lean", "def broken : Fin 3 := ⟨sorry, " + proof + "⟩")
            if trusted_lean:
                from lean_assess.compiler import elaborate

                return assess_programs([project(src, elaborate(src))], policy, baseline)
            return assess({src.path: src.text}, policy, baseline)

        a = analyze("by sorry")
        b = analyze("by\n  sorry", a)
        self.assertEqual(a["score"], b["score"])
        self.assertEqual(a["summary"]["program_lines"], b["summary"]["program_lines"])
        self.assertEqual(b["comparison"]["new"], 0)
        self.assertEqual(b["comparison"]["resolved"], 0)
        self.assertTrue(gate(b, fail_on="error")["passed"])

    def test_reflow(self):
        self.assert_reflow(False)

    @unittest.skipUnless(shutil.which("lean"), "Lean is optional")
    def test_trusted_projection(self):
        self.assert_mixed(trusted(MIXED))
        self.assertEqual(holes(trusted(ALIASES)), [])
        self.assert_reflow(True)

    @unittest.skipUnless(shutil.which("lean"), "Lean is optional")
    def test_no_compiler_proof_context_or_unused_variable_bias(self):
        def run(hyp, p):
            return trusted(f"""/-- Returns a value. -/
def compute (n : Nat) : Nat := by
  have {hyp} : {p} := by rfl
  exact 1
def broken (n : Nat) : Nat := by
  have {hyp} : {p} := by rfl
  done
""")

        a = run("sensitiveFact", "1 = 1")
        b = run("otherFact", "n = n")
        self.assertNotIn("sensitiveFact", str(a["findings"]))
        self.assertNotIn("otherFact", str(b["findings"]))
        self.assertIn("⊢ Nat", str(a["findings"]))
        self.assertEqual(a["score"], b["score"])
        self.assertEqual(
            [d["fingerprint"] for d in a["findings"]], [d["fingerprint"] for d in b["findings"]]
        )
