"""Check the input roles of annotated values, dependent branches and forwarded callbacks."""

from __future__ import annotations

import re
import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

# VALUE is a missing Nat in the exercise. Every remaining sorry is a proof.
WORK = """def direct : Fin 8 := (⟨1, sorry⟩ : Fin 8)
def ascribed (flag : Bool) : Fin 8 :=
  match flag with
  | true => (⟨1, sorry⟩ : Fin 8)
  | false => (⟨2, sorry⟩ : Fin 8)
def exactTyped : Fin 8 := by
  exact (⟨2, sorry⟩ : Fin 8)
def byFlag (b : Bool) : Fin 8 :=
  if b then (⟨2, sorry⟩ : Fin 8) else (⟨7, sorry⟩ : Fin 8)
def byEquation : Bool → Fin 8
  | true => (⟨1, sorry⟩ : Fin 8)
  | false => (⟨2, sorry⟩ : Fin 8)
def castValue (p : Nat × Nat) : Fin 8 := ⟨p.2 % 8, Nat.mod_lt _ (by decide)⟩
def input (flag : Bool) : Fin 8 :=
  castValue <| match flag with
  | true => (⟨1, VALUE⟩ : Nat × Nat)
  | false => (⟨2, VALUE⟩ : Nat × Nat)
#guard direct.val == 1
#guard (ascribed true).val == 1
#guard (ascribed false).val == 2
#guard exactTyped.val == 2
#guard (byFlag false).val == 7
#guard (byEquation false).val == 2

/-- Use a calculation then a verification. -/
def blend (b : Bool) : (Nat → Nat) → (True → Nat) → Nat :=
  dite (b = true)
    (fun _ ↦ fun f ↦ fun g ↦ f VALUE + g sorry)
    (fun _ ↦ fun f ↦ fun g ↦ g sorry + f VALUE)

def plain (b : Bool) : (True → Nat) → Nat :=
  if b then (fun f ↦ f sorry) else (fun g ↦ g sorry)
def spelled (b : Bool) : (True → Nat) → Nat :=
  ite (b = true) (fun f ↦ f sorry) (fun g ↦ g sorry)
def withProof (b : Bool) : (True → Nat) → Nat :=
  dite (b = true) (fun _ ↦ fun f ↦ f sorry) (fun _ ↦ fun g ↦ g sorry)
def withProof2 (b : Bool) : (True → Nat) → Nat :=
  dite (b = true) (fun _ f ↦ f sorry) (fun _ g ↦ g sorry)
def withProof3 (b : Bool) : (True → Nat) → Nat :=
  if _ : b = true then fun f ↦ f sorry else fun g ↦ g sorry
def withData (b : Bool) : (Nat → Nat) → Nat :=
  dite (b = true) (fun _ ↦ fun f ↦ f VALUE) (fun _ ↦ fun g ↦ g VALUE)
def withBoth (b : Bool) : (True → Nat → Nat) → Nat :=
  dite (b = true) (fun _ ↦ fun f ↦ f sorry VALUE) (fun _ ↦ fun g ↦ g sorry VALUE)
#guard plain true (fun _ ↦ 3) == 3
#guard spelled false (fun _ ↦ 4) == 4
#guard withProof true (fun _ ↦ 5) == 5
#guard withProof2 false (fun _ ↦ 6) == 6
#guard withProof3 true (fun _ ↦ 7) == 7

/-- Keep a bounded result through parentheses. -/
def unroll (b : Bool) : Fin 8 :=
  ((if b then ⟨3, sorry⟩ else ⟨1, sorry⟩) : Fin 8)
def unfoldIndex (b : Bool) : Fin 8 :=
  (if b then ⟨3, sorry⟩ else ⟨1, sorry⟩ : Fin 8)
def moveProof : Nat := (⟨3, sorry⟩ : Fin 8).val
def moveValue : Nat := (⟨3, VALUE⟩ : Nat × Nat).2
def branchPair (b : Bool) : Fin 8 × (Nat × Nat) :=
  if b then ((⟨2, sorry⟩ : Fin 8), (⟨3, VALUE⟩ : Nat × Nat))
  else ((⟨1, sorry⟩ : Fin 8), (⟨4, VALUE⟩ : Nat × Nat))
def branchPairAgain (b : Bool) : Fin 8 × (Nat × Nat) :=
  if b then ((⟨2, sorry⟩, (3, VALUE)) : Fin 8 × (Nat × Nat))
  else ((⟨1, sorry⟩, (4, VALUE)) : Fin 8 × (Nat × Nat))
def pairedStep : Nat × Fin 8 := by
  constructor
  exact VALUE
  exact (⟨4, sorry⟩ : Fin 8)
def pairedStepAgain : Fin 8 × Nat := by
  constructor
  · exact (⟨4, sorry⟩ : Fin 8)
  · exact VALUE
def positioned (i : Nat) : Nat :=
  let outside := (by exact ⟨VALUE, sorry⟩ : Fin 8)
  outside.val + i
def missBoth : Fin 8 := (⟨VALUE, sorry⟩ : Fin 8)
def boxedIndex (b : Bool) : {n : Nat // n < 10} :=
  if b then (⟨4, sorry⟩ : {n : Nat // n < 10})
  else (⟨2, sorry⟩ : {n : Nat // n < 10})
def sideValue (f : Nat × Nat → Fin 8) : Fin 8 :=
  f (⟨1, VALUE⟩ : Nat × Nat)
def indirect (f : Fin 8 → Nat) : Nat :=
  f (⟨1, sorry⟩ : Fin 8)
#guard (unroll true).val == 3
#guard (unfoldIndex false).val == 1
#guard moveProof == 3
#guard (boxedIndex false).val == 2
#guard indirect Fin.val == 1

/-- A dependent branch accepts a hypothesis before both functions. -/
def together (b : Bool) : (Nat → Nat) → (True → Nat) → Nat :=
  _root_.dite (b = true)
    (fun _ f g ↦ g sorry + f VALUE)
    (fun _ f g ↦ f VALUE + g sorry)
def separated (b : Bool) : (True → Nat) → (Nat → Nat) → Nat :=
  @dite _ (b = true) (inferInstance)
    (fun _ g ↦ fun f ↦ f VALUE + g sorry)
    (fun _ ↦ fun g f ↦ g sorry + f VALUE)
def conditional (b : Bool) : (True → Nat) → (Nat → Nat) → Nat :=
  ite (b = true)
    (fun g f ↦ f VALUE + g sorry)
    (fun g f ↦ g sorry + f VALUE)
def byFlagAgain (b : Bool) : (True → Nat) → (Nat → Nat) → Nat :=
  if _ : b = true then fun g ↦ fun f ↦ f VALUE + g sorry
  else fun g f ↦ g sorry + f VALUE
def guarded (b : Bool) : (True → Nat) → (True → Nat) → Nat :=
  dite (b = true)
    (fun _ f g ↦ g sorry + f sorry)
    (fun _ ↦ fun f g ↦ f sorry + g sorry)
#guard guarded false (fun _ => 5) (fun _ => 4) == 9

/-- Identity can pass a callback on unchanged. -/
def plainId (read : True → Nat) : Nat := id read sorry
def parentId (read : True → Nat) : Nat := (id read) sorry
def parentArg (read : True → Nat) : Nat := id (read) sorry
def fullId (read : True → Nat) : Nat := _root_.id read sorry
def explicitId (read : True → Nat) : Nat := @id _ read sorry
def aliasId (read : True → Nat) : Nat :=
  let run := read
  (id run) sorry
def holeId (read : Nat → True → Nat) : Nat := id read VALUE sorry
def asNumber (_ : True → Nat) (n : Nat) := n + 4
def customId (read : True → Nat) : Nat :=
  let id := asNumber
  id read VALUE
def namedId (read : True → Nat) (id : (True → Nat) → Nat → Nat) : Nat :=
  id read VALUE
def stillId (read : True → Nat) : Nat :=
  let id := asNumber
  id read VALUE + _root_.id read sorry
def onlyOne (f : True → Nat) : Nat :=
  asNumber (id f) VALUE
namespace Store
def id (read : True → Nat) (n : Nat) : Nat := asNumber read n
def useId (read : True → Nat) : Nat :=
  id read VALUE + _root_.id read sorry
end Store
#guard plainId (fun _ => 7) == 7
#guard parentId (fun _ => 3) == 3
#guard parentArg (fun _ => 9) == 9
#guard fullId (fun _ => 4) == 4
#guard explicitId (fun _ => 5) == 5
#guard aliasId (fun _ => 6) == 6

"""

CHECKS = """#guard (input true).val == 1
#guard (input false).val == 1
#guard blend true Nat.succ (fun _ => 4) == 6
#guard blend false Nat.succ (fun _ => 4) == 6
#guard withData true Nat.succ == 2
#guard withData false Nat.succ == 2
#guard withBoth true (fun _ x => x + 4) == 5
#guard withBoth false (fun _ x => x + 4) == 5
#guard moveValue == 1
#guard (branchPair true).2.2 == 1
#guard (branchPair false).2.2 == 1
#guard (branchPairAgain true).2.2 == 1
#guard (branchPairAgain false).2.2 == 1
#guard pairedStep.1 == 1
#guard pairedStepAgain.2 == 1
#guard positioned 5 == 6
#guard missBoth.val == 1
#guard (sideValue castValue).val == 1
#guard together true Nat.succ (fun _ => 3) == 5
#guard together false Nat.succ (fun _ => 3) == 5
#guard separated true (fun _ => 3) Nat.succ == 5
#guard separated false (fun _ => 3) Nat.succ == 5
#guard conditional true (fun _ => 3) Nat.succ == 5
#guard conditional false (fun _ => 3) Nat.succ == 5
#guard byFlagAgain true (fun _ => 3) Nat.succ == 5
#guard byFlagAgain false (fun _ => 3) Nat.succ == 5
#guard holeId (fun x _ => x) == 1
#guard customId (fun _ => 3) == 5
#guard namedId (fun _ => 4) asNumber == 5
#guard stillId (fun _ => 3) == 8
#guard onlyOne (fun _ => 3) == 5
#guard Store.useId (fun _ => 3) == 8
"""


def exercise(*, proof=False, repair=False):
    text = WORK
    if proof:
        # A missing index is opaque. Defer its bound until the value exists.
        if not repair:
            text = text.replace("⟨VALUE, sorry⟩", "⟨VALUE, BOUND⟩")
        text = text.replace("sorry", "(by decide)").replace("BOUND", "(by sorry)")
    if repair:
        return text.replace("VALUE", "1") + CHECKS, []
    sites = [
        (i, m.start() + 1)
        for i, line in enumerate(text.splitlines(), 1)
        for m in re.finditer("VALUE", line)
    ]
    return text.replace("VALUE", "sorry"), sites


class TypedResults(unittest.TestCase):
    def check_report(self, report, sites, guards):
        self.assertEqual(report["summary"]["checks"], guards)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        problems = [
            (d["rule"], d["line"], d["column"])
            for d in report["findings"]
            if d["severity"] == "error"
        ]
        self.assertEqual(problems, [("COR001", r, c) for r, c in sites])

    def verify(self, read):
        original, sites = exercise()
        self.assertEqual(len(sites), 32)
        before = read(original)
        self.check_report(before, sites, 23)
        revised, moved = exercise(proof=True)
        edited = read(revised, baseline=before)
        self.check_report(edited, moved, 23)
        self.assertEqual(edited["score"], before["score"])
        self.assertEqual(edited["comparison"]["new"], 0)
        self.assertEqual(edited["comparison"]["resolved"], 0)
        solved, _ = exercise(proof=True, repair=True)
        self.assertNotIn("sorry", solved)
        final = read(solved, baseline=edited)
        self.check_report(final, [], 55)
        cleared = final["comparison"]["resolved_findings"]
        self.assertEqual(sum(d["rule"] == "COR001" for d in cleared), len(sites))

    def test_source(self):
        self.verify(lambda text, baseline=None: assess({"Readings.lean": text}, baseline=baseline))

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_lean(self):
        self.verify(evaluate)
