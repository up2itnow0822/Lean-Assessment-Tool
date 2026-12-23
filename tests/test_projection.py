"""Proof edits must never move the score or contaminate the excerpts."""

import unittest

from lean_assess.engine import assess
from lean_assess.lexer import lex
from lean_assess.model import Source
from lean_assess.proofs import project


def report(code: str) -> dict:
    return assess({"Input.lean": code})


def rules(code: str) -> list[str]:
    return [d["rule"] for d in report(code)["findings"]]


def names(code: str) -> list[str]:
    return [u.name for u in project(Source("M.lean", code)).units]


class ProjectionTests(unittest.TestCase):
    def test_empty_scope_is_not_a_perfect_score(self):
        for text in (
            "",
            "/- just comments -/",
            "import Std\ntheorem t : True := sorry",
            "@[simp] private lemma t : True := by\n\tsorry   \n",
        ):
            with self.subTest(text=text):
                r = report(text)
                self.assertIsNone(r["score"]["overall"])
                self.assertEqual(r["findings"], [])
                self.assertEqual(set(r["score"]["dimensions"].values()), {None})

    def test_inserting_and_changing_proofs_is_score_invariant(self):
        before = 'unsafe def risky:Nat := panic! "no"\n'
        after = "def ok (b : Bool) : Bool := if b then true else false\n"
        ref = report(before + after)
        forms = [
            "theorem t : True := by\n  exact True.intro",
            "@[simp] private theorem a (n : Nat) : n = n := by\n  sorry   ",
            "lemma eq : ∀ x : Nat, x = x\n | _ => rfl",
            "example : True := by\n  have h : True := sorry\n  exact h",
            "set_option maxHeartbeats 123 in\ntheorem t : True := sorry",
            "mutual\n  theorem a : True := sorry\n  theorem b : True := sorry\nend",
            "def inferred := True.intro",
            "theorem h : True := by\n  exact (by\n   \tsorry) -- panic! unsafeCast ",
            "def h (p : Prop) (hp : p) : p := by sorry",
            "instance : Nonempty Nat := by sorry",
        ]
        for proof in forms:
            with self.subTest(proof=proof):
                test = report(before + proof + "\n" + after)
                self.assertEqual(ref["score"], test["score"])
                self.assertEqual(ref["summary"]["units"], test["summary"]["units"])
                self.assertEqual(
                    [d["fingerprint"] for d in ref["findings"]],
                    [d["fingerprint"] for d in test["findings"]],
                )
                self.assertNotIn("sorry", str(test["findings"]))

    def test_excludes_embedded_tactics_and_keeps_data(self):
        program = """def f : Fin 3 := ⟨0, by sorry⟩
def g : Nat := by
  have h : True := by
    sorry
  exact panic! "missing"
def test (n : Nat) : Nat :=
  let h : n = n := by sorry
  n
decreasing_by sorry
"""
        r = report(program)
        self.assertNotIn("COR001", rules(program))
        self.assertIn("COR002", rules(program))
        self.assertEqual(r["summary"]["embedded_excluded"], 4)
        self.assertNotIn("sorry", str(r["findings"]))

    def test_computation_and_predicates_stay_visible(self):
        code = """namespace Cases
def P (n : Nat) : Prop := n = 0
def h : P 0 := sorry
def inferred := True.intro
def two : Nat := by exact sorry
example : Nat := by exact sorry
instance : Inhabited Nat := by exact sorry
end Cases
"""
        self.assertEqual(names(code), ["Cases.P", "Cases.two", "<example>", "<instance>"])
        self.assertEqual(rules(code).count("COR001"), 3)

    def test_nested_comments_raw_literals_and_quotation(self):
        code = """/- outer /- theorem nope := sorry -/ end -/
def str : String := "panic! -- sorry /-"
def raw : String := r##"IO.Process.spawn " unsafeCast"##
def q := `(tactic| sorry)
def char : Char := '-'
def «strange name» := "admit"
def ok : String := s!"{1}[{2}]"
"""
        self.assertEqual(len(names(code)), 6)
        self.assertFalse([x for x in rules(code) if x.startswith(("COR", "SEC"))])

    def test_interpolation_and_unicode_coordinates(self):
        c = 'def π (α : Nat) := s!"{panic! "missing"}"\r\n'
        d = next(x for x in report(c)["findings"] if x["rule"] == "COR002")
        self.assertEqual(d["column"], c.index("panic!") + 1)
        self.assertNotIn("missing", d["excerpt"])
        self.assertEqual(d["line"], 1)

    def test_program_layout_and_scopes(self):
        c = """module
def inside : Nat := 0
@[expose] public section
namespace A.B
/-- Returns an answer. -/
@[inline] def answer : Nat := 42
private def aux := 2
def shown := 4
end A.B
end
"""
        self.assertEqual(names(c), ["inside", "A.B.answer", "A.B.aux", "A.B.shown"])
        self.assertEqual(rules(c), ["CLR001", "CLR002"])

    def test_regressions_observed_in_release_sources(self):
        code = """noncomputable def f : Bool :=
  open scoped Classical in
  true
instance : Self Nat Nat where
def g : Vector Nat 0 :=
  if True then
    #v[]
  else #v[]
def field (n : Nat) : Nat :=
  (fun x =>
    let rec loop (y : Nat) : Nat := y
    termination_by structural y
    loop x) n
"""
        self.assertNotIn("COR005", rules(code))
        self.assertEqual(len(names(code)), 4)

    def test_verso_documentation_is_not_linted_as_a_program(self):
        code = 'import VersoManual\n#doc (Manual) "Definitions" =>\n\ndef f : Nat := sorry\n'
        r = report(code)
        self.assertEqual(r["summary"]["unknown_commands"], 1)
        self.assertEqual(r["summary"]["units"], 0)

    def test_malformed_input_is_visible(self):
        for code in ['def f := "broken', "def f := (1", "def f : Nat :=", "def f := 1 /-oops"]:
            with self.subTest(code=code):
                self.assertIn("COR005", rules(code))
        self.assertEqual(len(lex(Source("x", "/- /- */ -/ -/")).tokens), 0)
