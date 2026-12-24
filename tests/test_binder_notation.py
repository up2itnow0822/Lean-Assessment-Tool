"""Lean terms that share a leading token with an existential or a function argument."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.lexer import lex
from lean_assess.model import Source
from lean_assess.notation_forms import Form, binder_operators, covered_operators
from lean_assess.precedence import Operator

from .test_cli import cli
from .test_coursework import holes, positions

ACTUAL_BINDERS = """def Ticket (α β : Type) : Type := α × β
def Good (n : Nat) : Prop := n > 0
section
local notation "∃ " a " taggedWith " b => Ticket a b
example : ∃ Nat taggedWith Bool := sorry
example : ∃ x : Nat, True := §
example : ∃ y : Nat × Nat, y.1 = y.2 := §
example : ∃ n, Good n := §
example : True ×' ∃ n, Good n := §
example : Nat ×' ∃ n, Good n := sorry
end
section
local notation "∃ " "[" a ", " b "]" => Ticket a b
example : ∃ [Nat, Bool] := sorry
example : ∃ p : Nat × Bool, p.1 = 3 := §
example : ∃ n, Good n := §
end
section
local notation "∃[" a ", " b "]" => Ticket a b
example : ∃[Nat, Bool] := sorry
example : ∃ n : Nat, n = 2 := §
end
section
local infix:40 " ∃ " => Ticket
example : Nat ∃ Bool := sorry
example : ∃ x : Nat, x = 1 := §
example : ∃ n, Good n := §
example : True ×' ∃ n, Good n := §
end
section
local notation "exists " a " pairsWith " b => Ticket a b
example : exists Nat pairsWith String := sorry
example : exists p : Nat × Nat, p.1 = p.2 := §
example : exists n, Good n := §
end
"""

TYPED_WRAPPERS = """def Within (shift used limit : Nat) : Prop := shift + used ≤ limit
local infix:60 " fitsIn " => Within 2
local notation:60 "∃ₛ " x ", " y:61 => Within 2 x y
local notation:max "fitsIn[" x ", " y "]" => Within 2 x y
example : (fun b : Prop => b) (1 fitsIn 4) := §
example : (fun b : Prop => b) (∃ₛ 1, 4) := §
example : (fun (b : Prop) => b) fitsIn[1, 4] := §
example : (fun (b : Prop) => b) (fitsIn[1, 4]) := §
example : (fun b : Sort 0 => b ∧ True) (1 fitsIn 4) := §
example : (λ (b : Prop) ↦ b) (1 fitsIn 4) := §
example : (λ b : Prop ↦ b) (∃ₛ 2, 5) := §
example : (fun b : Prop => Decidable b) (1 fitsIn 4) := sorry
example : (fun b : Prop => b → Nat) (∃ₛ 2, 5) := sorry
example : (fun b : Type => b) Nat := sorry
example : (fun (b : Type) => b) (Decidable (1 fitsIn 4)) := sorry
example : (fun b : Prop => Nat ×' b) (1 fitsIn 4) := sorry
example : (fun p : Nat → Prop => p 1) (fun n => n = 1) := §
"""


class CountReads(list):
    """Count indexed token reads independently of machine speed."""

    reads = 0

    def __getitem__(self, item):
        self.reads += 1
        return super().__getitem__(item)


class BinderNotation(unittest.TestCase):
    def test_editing_evidence_preserves_program_results(self):
        for fixture in (ACTUAL_BINDERS, TYPED_WRAPPERS):
            with self.subTest(first=fixture.splitlines()[0]):
                before, after = [
                    assess({"Example.lean": fixture.replace("§", body)})
                    for body in ("sorry", "by\n  let privateRevision := [42].head!\n  exact sorry")
                ]
                self.assertEqual(holes(before), positions(fixture))
                self.assertEqual(before["summary"]["proofs_excluded"], fixture.count("§"))
                self.assertEqual(before["score"], after["score"])
                self.assertEqual(before["summary"], after["summary"])
                self.assertEqual(
                    [f["fingerprint"] for f in before["findings"]],
                    [f["fingerprint"] for f in after["findings"]],
                )
                self.assertNotIn("privateRevision", json.dumps(after))

    def test_incomplete_search_keeps_the_program_type(self):
        for count in (7, 8, 9, 10):
            with self.subTest(count=count):
                source = (
                    "def Pair (X Y : Type) := X × Y\n"
                    + "".join(
                        f'local notation "∃c{i} " x ", " y => Pair x y\n' for i in range(count)
                    )
                    + 'local notation "∃data " x ", " y => Pair x y\n'
                    + "example : ∃data Nat, Bool := sorry\n"
                )
                self.assertEqual(holes(assess({"Example.lean": source})), positions(source))

    def test_shared_domains_take_linear_index_reads(self):
        form = Form(("∃", None, "taggedWith", None), Operator((), None, False), frozenset())
        for count in (12, 48, 96):
            with self.subTest(binders=count):
                names = " ".join(f"x{i}" for i in range(count))
                text = f"∃ {names} : Nat, x0 = 3 ∧ ∃ y z : Nat, y = z"
                tokens = CountReads(lex(Source("Example.lean", text)).tokens)
                self.assertEqual(binder_operators(tokens, {"∃": [form]}), frozenset())
                top = list(range(len(tokens)))
                self.assertEqual(covered_operators([form], tokens, {}, top), {})
                self.assertLessEqual(tokens.reads, 8 * len(tokens))

    @unittest.skipUnless(shutil.which("lean"), "Compiler comparison requires Lean")
    def test_lean_accepts_both_programs_and_confirms_their_holes(self):
        for fixture in (ACTUAL_BINDERS, TYPED_WRAPPERS):
            with self.subTest(first=fixture.splitlines()[0]):
                run = cli("-", "--trusted-lean", "-f", "json", text=fixture.replace("§", "sorry"))
                self.assertEqual(run.returncode, 0, run.stderr)
                report = json.loads(run.stdout)
                self.assertEqual(report["mode"], "trusted")
                self.assertEqual(holes(report), positions(fixture))
                self.assertEqual(report["summary"]["proofs_excluded"], fixture.count("§"))
                self.assertNotIn("COR006", {d["rule"] for d in report["findings"]})
