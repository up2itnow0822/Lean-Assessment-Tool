"""Data arguments and proof fields must stay separate when their syntax is identical."""

from __future__ import annotations

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

RETURNED = """def adjust (v : (Nat × Nat) × (Nat × Nat)) : Fin 8 × Fin 9 :=
  (⟨v.1.2 % 8, Nat.mod_lt _ (by decide)⟩, ⟨v.2.2 % 9, Nat.mod_lt _ (by decide)⟩)
def pipeValue : Fin 8 × Fin 9 := by
  exact (⟨1, sorry⟩, ⟨2, sorry⟩)
    |> adjust
def plainValue : Fin 8 × Fin 9 := by
  exact (⟨1, sorry⟩, ⟨2, sorry⟩) |> adjust
def separate : Fin 8 × Fin 9 := by
  constructor
  · exact ⟨1, sorry⟩
  · exact ⟨2, sorry⟩
def separate2 : Fin 8 × Fin 9 := by
  constructor
  exact ⟨1, sorry⟩
  exact ⟨2, sorry⟩
def grouped : Fin 8 × Fin 9 := by
  refine (⟨1, ?_⟩, ⟨2, ?_⟩)
  · exact sorry
  · exact sorry
def condition (b : Bool) : (True → Nat) → Nat :=
  if b then fun f ↦ f sorry else fun g ↦ g sorry
def matched (b : Bool) : (True → Nat) → Nat :=
  match b with
  | true => fun f ↦ f sorry
  | false => fun g ↦ g sorry
def afterLet : (True → Nat → Nat) → Nat :=
  let n := 3
  fun f ↦ f sorry n
#guard separate.2.val == 2
#guard separate2.2.val == 2
#guard grouped.2.val == 2
#guard condition true (fun _ ↦ 9) == 9
#guard matched false (fun _ ↦ 9) == 9
#guard afterLet (fun _ n ↦ n + 3) == 6
"""

SCOPES = """def slot : (True → Nat) → (Nat → Nat) → Nat :=
  fun f ↦ fun f ↦ f sorry
def recase : (True → Nat) → Nat :=
  fun f ↦
    let f : Nat → Nat := Nat.succ
    f sorry
def mention : (True → Nat) → Nat :=
  fun f ↦
    let g := f
    g sorry
def partialAssignment : Nat × Fin 9 := by
  constructor
  exact sorry
  exact ⟨2, sorry⟩
def stacked : Fin 8 × Fin 9 := by
  refine (⟨?_, ?_⟩, ⟨?_, ?_⟩)
  · exact sorry
  · exact sorry
  · exact sorry
  · exact sorry
def intro : Fin 8 × Fin 9 := by
  constructor
  · refine ⟨1, ?_⟩
    exact sorry
  · refine ⟨2, ?_⟩
    exact sorry
def proofWithin : Bool → (True → Nat) → Nat
  | true => fun f ↦ f sorry
  | false => fun f ↦ f sorry
#guard proofWithin true (fun _ ↦ 20) == 20
#guard mention (fun _ ↦ 3) == 3
#guard intro.2.val == 2
"""

METHODS = """/-- Choose the first available shelf, where zero means there is no shelf. -/
def chooseShelf : ∀ {n : Nat}, (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, openAt => by
    exact
      Option.casesOn (@chooseShelf n (fun i ↦ openAt (i.castLT sorry)))
        (if openAt (Fin.last n) then some (Fin.last n) else none) fun i ↦
        some (i.castLT sorry)

/-- Check a value after widening an index. -/
def widen : Fin 9 → Fin 10 :=
  fun i ↦ i.castLE sorry

/-- A receiver with an unrelated method. -/
structure Shelf where
  size : Nat

/-- This method takes an amount. -/
def Shelf.castLT (x : Shelf) (units : Nat) : Nat := x.size + units

/-- The method on a shelf consumes data. -/
def booked : Shelf → Nat :=
  fun i ↦ i.castLT sorry

/-- A local binding has a separate receiver. -/
def inner (n : Nat) : Fin 7 → Nat :=
  fun i ↦
    let grown : Fin 8 := i.castLT sorry
    let i : Shelf := ⟨n⟩
    i.castLT sorry + grown.val

#guard (chooseShelf (n := 4) (fun x => x.val == 2)).map Fin.val == some 2
#guard (chooseShelf (n := 4) (fun _ => false)).isNone
#guard (widen 4).val == 4
"""

CONSTRUCTION = """/-- Convert the second component of an ordinary pair. -/
def single (v : Nat × Nat) : Fin 8 := ⟨v.2 % 8, Nat.mod_lt _ (by decide)⟩
def argument (b : Bool) : Fin 8 :=
  single (if b then ⟨1, sorry⟩ else ⟨1, sorry⟩)
def retyped : Fin 8 := by
  exact ⟨1, sorry⟩ |> single
def one : Fin 7 := by
  constructor
  exact sorry
  exact 3
def oneBullet : Fin 7 := by
  constructor
  · exact sorry
  · exact 3
def named : Fin 8 × Fin 9 := by
  constructor
  case snd => exact ⟨3, sorry⟩
  case fst => exact ⟨2, sorry⟩
def together : Fin 8 × Fin 9 := by
  constructor <;> exact ⟨2, sorry⟩
def twins : Fin 8 × (Nat × Nat) := by
  constructor <;> exact ⟨1, sorry⟩
def similarly : Fin 8 × Fin 9 := by
  constructor
  all_goals exact ⟨2, sorry⟩
def sameInput : Fin 8 × (Nat × Nat) := by
  constructor
  all_goals exact ⟨1, sorry⟩
def withNames : Fin 8 × Nat := by
  constructor
  case snd => exact sorry
  case fst => exact ⟨2, sorry⟩
#guard one.val == 3
#guard oneBullet.val == 3
#guard named.1.val == 2
#guard named.2.val == 3
#guard together.1.val == 2
#guard similarly.2.val == 2
"""

NESTED_TACTICS = """def leftOnly : Nat × Fin 8 := by
  constructor
  exact (by sorry)
  exact ⟨1, sorry⟩
def rightOnly : Fin 8 × Nat := by
  constructor
  · exact ⟨1, sorry⟩
  · exact (by sorry)
def ordered : Fin 8 × Nat := by
  constructor
  case snd => exact (by sorry)
  case fst => exact ⟨1, sorry⟩
def mixed : Fin 8 × (Nat × Nat) := by
  constructor
  all_goals exact ⟨1, by sorry⟩
def leftInner : (Nat × Nat) × Fin 8 := by
  constructor
  · exact ⟨1, by sorry⟩
  · exact ⟨1, sorry⟩
def opened : Nat × Fin 8 := by
  constructor
  · let i := 1
    exact (by sorry)
  · exact ⟨1, sorry⟩
def curried : Bool → (True → Nat) → Nat :=
  fun b ↦ if b then fun f ↦ f sorry else fun f ↦ f sorry
def choose : Bool → Bool → (True → Nat) → Nat
  | true, true => fun f ↦ f sorry
  | _, _ => fun f ↦ f sorry
def applied (b : Bool) : (True → Nat) → Nat := by
  exact fun f ↦ if b then f sorry else f sorry
#guard curried true (fun _ => 1) == 1
#guard choose true true (fun _ => 2) == 2
#guard applied true (fun _ => 3) == 3
"""

ENDINGS = """/-- The next clause belongs to termination checking. -/
def bottom (n : Nat) : Fin 8 :=
  if h : 0 < n then bottom (n-1) else ⟨sorry, sorry⟩
termination_by n
decreasing_by omega

/-- The requested result has a bound, its input is an ordinary pair. -/
def reduceOne (v : Nat × Nat) : Fin 8 := ⟨v.2 % 8, Nat.mod_lt _ (by decide)⟩
def converted (b : Bool) : Fin 8 :=
  reduceOne (match b with | true => ⟨1, sorry⟩ | false => ⟨2, sorry⟩)
"""

# Source positions recorded before any proof replacement or assessment.
SAMPLES = [
    (ENDINGS, [(3, 40), (10, 41), (10, 63)], set()),
    (NESTED_TACTICS, [(3, 13), (8, 15), (11, 25), (15, 26), (18, 18), (23, 15)], {26, 28, 29, 31}),
    (RETURNED, [(4, 14), (4, 26), (7, 14), (7, 26)], {21, 24, 25, 28}),
    (SCOPES, [(2, 21), (6, 7), (13, 9), (17, 11), (19, 11)], {10, 28, 29}),
    (METHODS, [(23, 20), (30, 14)], set()),
    (CONSTRUCTION, [(4, 25), (4, 41), (6, 13), (22, 29), (28, 23), (31, 21)], set()),
]

EXTRA = """#guard pipeValue.1.val == 1
#guard plainValue.2.val == 1
#guard slot (fun _ => 0) Nat.succ == 2
#guard recase (fun _ => 0) == 2
#guard partialAssignment.1 == 1
#guard stacked.2.val == 1
#guard booked ⟨5⟩ == 6
#guard inner 3 2 == 6
#guard (argument true).val == 1
#guard retyped.val == 1
#guard twins.2.2 == 1
#guard sameInput.2.2 == 1
#guard withNames.2 == 1
#guard leftOnly.1 == 1
#guard rightOnly.2 == 1
#guard ordered.2 == 1
#guard mixed.2.2 == 1
#guard leftInner.1.2 == 1
#guard opened.1 == 1
#guard (bottom 3).val == 1
#guard (converted true).val == 1
#guard (converted false).val == 1
"""


def replacement(code, row):
    # A shared step can require both a Nat and a proof.
    if code == CONSTRUCTION and row in {22, 28}:
        return "(by first | exact 1 | decide)"
    if code == NESTED_TACTICS:
        return "first | exact 1 | decide" if row == 15 else "exact 1"
    return "1"


def program(*, proof=False, repair=False):
    all_lines = []
    positions = []
    for code, sites, proofs in SAMPLES:
        lines = code.splitlines()
        positions.extend((len(all_lines) + r, c) for r, c in sites)
        if proof:
            for r in proofs:
                lines[r - 1] = lines[r - 1].replace("sorry", "True.intro")
        if repair:
            for r, c in reversed(sites):
                value = replacement(code, r)
                line = lines[r - 1]
                if line[c - 1 : c + 4] != "sorry":
                    raise ValueError("The recorded value moved")
                lines[r - 1] = line[: c - 1] + value + line[c + 4 :]
        all_lines.extend([*lines, ""])
    return "\n".join(all_lines) + (EXTRA if repair else ""), positions


def problems(report):
    return [
        (d["rule"], d["line"], d["column"]) for d in report["findings"] if d["severity"] == "error"
    ]


class ReturnedBranches(unittest.TestCase):
    def verify(self, read):
        code, sites = program()
        expected = [("COR001", r, c) for r, c in sites]
        original = read(code)
        self.assertEqual(original["summary"]["checks"], 21)
        self.assertEqual(problems(original), expected)
        self.assertEqual(original["files"][0]["uncertain_regions"], 0)
        proof = read(program(proof=True)[0], baseline=original)
        self.assertEqual(problems(proof), expected)
        self.assertEqual(proof["score"], original["score"])
        for k in ["new", "resolved"]:
            self.assertEqual(proof["comparison"][k], 0)
        fixed = read(program(proof=True, repair=True)[0], baseline=proof)
        self.assertEqual(problems(fixed), [])
        self.assertEqual(fixed["summary"]["checks"], 43)
        cleared = fixed["comparison"]["resolved_findings"]
        self.assertEqual(sum(f["rule"] == "COR001" for f in cleared), len(sites))

    def test_source(self):
        self.verify(lambda text, baseline=None: assess({"Readings.lean": text}, baseline=baseline))

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_lean(self):
        self.verify(evaluate)
