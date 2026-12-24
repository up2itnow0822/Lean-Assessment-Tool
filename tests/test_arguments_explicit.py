"""Test complete Lean application sites and preserve the distinction through partial calls."""

from __future__ import annotations

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import errors, exercise
from .test_recursive_blocks import source

# The version with all proof and data markers replaced by sorry is checked
# against the same answer key as a version with unambiguous proof-only names.
CASES = """set_option linter.unusedVariables false
namespace Vectors
open scoped BitVec

def word {w : Nat} (x : BitVec w) (ok : True) (n : Nat) := n + x.toNat
def byte (x : BitVec 8) (ok : True) (n : Nat) := n + x.toNat
def other {w : Nat} (x : BitVec w) (n : Nat) (ok : True) := n + x.toNat
def choose (x : Nat) (ok : True) (n : Nat) := n + x
def bank (xs : Array Nat) (ok : True) (n : Nat) := n + xs.size

structure Unit8 where
  bits : BitVec 8
  valid : True
  key : Nat

def width (w : Nat) := word 3#w ?p %
def width2 (w : Nat) := word 0x3#(w + 1) ?p %
def one := word 1#8 ?p %
def two := other 0b101#16 % ?p
def width3 := word 1#(%) ?p %
def width4 := word 0#% ?p %
def inner := word 5#(by exact %) ?p %
def three (read : BitVec 4 → True → Nat → Nat) := read 0#4 ?p %
def checked : BitVec 8 := 1#'?p
def checkedN (n : Nat) : BitVec 8 := n#'?p
def checkedD : BitVec 8 := (%)#'?p
def checkedParam := byte 8#'?p ?p %
def checkedAtom (n : Nat) (h : n < 2^8) := byte n#'h ?p %
def checkedData := byte (%)#'?p ?p %
def checkedIndex (xs : Array Nat) := choose (xs[0]'?p) ?p %
def dIndex (xs : Array Nat) := choose (xs[(% : Nat)]'?p) ?p %
def standard : Unit8 := Unit8.mk 0#8 ?p %
def short : Unit8 := .mk 0#8 ?p %
def pushed := bank #[1,2,%] ?p %
def localValue : Nat :=
  let read (bits : BitVec 8) (valid : True) (n : Nat) := n
  read 5#8 ?p %
def mixed (w : Nat) := word 0#(w + 2) (ok := ?p) %
def eqTest : Nat := by
  refine word 1#3 ?_ ?_
  · exact ?p
  · exact %
def later := word 0#2 ?evidence ?num
where finally
  case evidence => exact ?p
  case num => exact %
end Vectors

namespace GeneratedInputs
namespace Parcel
def bounded (xs : Fin n) (ok : True) (k : Nat) : Nat := xs.val + k
def word (xs : BitVec w) (ok : True) (k : Nat) : Nat := xs.toNat + k
def combine (xs : List α) (ok : True) (k : Nat) : Nat := xs.length + k
def byOrder (x : Nat) (ok : x < n) (k : Nat) : Nat := x + k
def convert (a : Prop) (h : a ↔ b) [Decidable a] : Decidable b :=
  decidable_of_iff a h
def position (xs : Vector α n) (ok : True) (k : Nat) : Nat := k
def swap (x : Nat) (y : Fin n) (ok : True) (k : Nat) : Nat := k
def counted (xs : List α) (ys : List β) (ok : True) (k : Nat) := xs.length + ys.length + k
def defaultVal (value : α) (xs : List α) (ok : True) (k : Nat) := xs.length + k
def later (xs : List α) (h : True) (out : β) := out
end Parcel
open Parcel
def bound := @bounded 1 % ?p %
def byte := @word 8 % ?p %
def several := @combine Nat % ?p %
def ordered := @byOrder 7 % ?p %
def evaluated : Decidable True := @convert True (%) ?p %
def pos := @position Nat 3 % ?p %
def paired := @swap 2 % % ?p %
def counts := @counted Nat Bool % % ?p %
def other := @defaultVal Nat % % ?p %
def tail : Nat := @later Nat Nat % ?p %
def expr := @bounded 5 (by exact %) ?p %
def test := @word 8 0#8 ?p %
def complete := @bounded 3 ⟨0, Nat.zero_lt_succ _⟩ ?p 5
def localAlpha := @combine Nat [] ?p %
end GeneratedInputs

namespace ResultInputs
namespace Bin
def digits (x : Nat) (valid : True) : List α := []
def above (cells : Array (Fin n)) (valid : True) (z : Nat) := z
def related (k : Nat) (valid : k < n + 2) (x : Nat) := x
def checked (k : Nat) (valid : True) : Fin (n + 1) := ⟨0, Nat.succ_pos _⟩
def paired (x : List α) (p : α → Prop) (ok : True) (z : Nat) := z
def rank.{u} {α : Type u} (xs : List α) (ok : True) (z : Nat) := z
def ranked (n : Nat) (i : Fin n) (ok : True) (z : Nat) := z
def heaped (xs : List (List α)) (ok : True) (z : Nat) := z
def test (x : α) (h : x = y) (q : Nat) := q
def withClass [Inhabited α] (v : Nat) (h : True) : α := default
end Bin
open Bin
def a := @digits Nat % ?p
def b := @above 4 % ?p %
def c := @related 4 % ?p %
def d := @checked 5 % ?p
def e := @paired Nat % (fun t => t = 1) ?p %
def f := @rank Nat % ?p %
def g := @ranked % % ?p %
def h := @heaped Nat % ?p %
def i := @test Nat 5 % ?p %
def j := @withClass Nat % % ?p
end ResultInputs

namespace PartialCalls
namespace Packet
def sample (values : List α) (ok : True) (n : Nat) := n + values.length
def ranged (values : List α) (k : Nat) (ok : True) (n : Nat) := k + n
def latter (values : List α) (k : Nat) (ok : True) := k
def requireFirst (ok : True) (values : List α) (n : Nat) := n
def off (values : Fin (size+1)) (h : True) (n : Nat) := n
def narrow (values : Fin (n₁+1)) (h : True) (n : Nat) := n
def ordered (values : Fin (max n m + 1)) (h : True) (k : Nat) := k
end Packet
open Packet
def partial1 := (@sample Nat %) ?p %
def partial2 := ((@sample Nat %) ?p) %
def partial3 := (@sample Nat) % ?p %
def partial4 := (@sample) (% : List Nat) ?p %
def partial5 := @sample Nat % ?p
def partial6 : Nat := (@sample Nat % ?p) %
def partial7 := @sample Nat % ?p (by exact %)
def partial8 := @sample Nat % ?p <| %
def partial9 : Nat → Nat := @sample Nat % ?p
def partial10 := % |> @sample Nat % ?p
def partial11 := @latter Nat % % <| ?p
def partial12 := ?p |> @latter Nat % %
def partial13 := @latter Nat % % (by exact ?p)
def partial14 := @latter Nat % % <| by exact ?p
def partial15 := @requireFirst Nat ?p % %
def partial16 := @sample Nat % (n := %) (ok := ?p)
def partial17 := (sample (α := Nat) %) ?p %
def partial18 := ((@ranged Nat % %) ?p) %
def alpha := @off 3 % ?p %
def suffix := @narrow 3 % ?p %
def composite := @ordered 3 5 % ?p %
end PartialCalls

namespace Exported
namespace K
def new1 (xs : List Elem) (ok : True) (k : Nat) : Nat := xs.length + k
def new2 (xs : List Elem) (ok : True) (k : Nat) : Nat := xs.length + k
def new3 (xs : Array (Fin size)) (ok : True) (k : Nat) : Nat := xs.size + k
def new4 (xs : List (Fin (Nat.succ m))) (ok : True) (k : Nat) : Nat := xs.length + k
def new5 (xs : Vector Bank Len) (ok : True) (k : Nat) : Nat := xs.size + k
def new6 (xs : Vector α Len) (ok : True) (k : Nat) : Nat := xs.size + k
def new7 (x : Nat) (ok : some x = some x) (k : Nat) : Nat := x + k
def new8 (x : Nat) (ok : id x = x) (k : Nat) : Nat := x + k
def new9 (x : Nat) (ok : default = x) (k : Nat) : Nat := x + k
def new10 (x : Nat) (ok : x < limit) (k : Nat) : Nat := x + k
def new11 (x : Nat) (ok : x < Limit) (k : Nat) : Nat := x + k
def new12 (x : Fin (max Size Width + 1)) (ok : True) (k : Nat) : Nat := x.val + k
def new13 (x : Nat) (ok : ∀ y : Nat, x < y + bound) (k : Nat) : Nat := x + k
def new14 (xs : List (UInt8 × UInt32)) (ok : True) (k : Nat) : Nat := xs.length + k
def new15 (xs : Vector (Prod Nat Bool) n) (ok : True) (k : Nat) : Nat := xs.size + k
def new16 (xs : List String) (ok : True) (k : Nat) : Nat := xs.length + k
def new17 (xs : List α) (ok : True) (k : Nat) : Option α := xs[k]?
def new18 (xs : List α) (ok : ∀ x : α, some x ≠ none) (k : Nat) := k
def new19 (xs : Vector α (min x y + 1)) (ok : True) (k : Nat) := k
def new20 (xs : List (Fin (width + 1))) (ok : True) (k : Nat) : IO Nat := pure (k + xs.length)
end K
open K
def ans1 := @new1 Nat % ?p %
def ans2 := (@new2 Nat %) ?p %
def ans3 := @new3 4 % ?p %
def ans4 := @new4 4 % ?p %
def ans5 := @new5 Bool 4 % ?p %
def ans6 := @new6 Nat 4 % ?p %
def ans7 := @new7 % ?p %
def ans8 := @new8 % ?p %
def ans9 := @new9 % ?p %
def ans10 := @new10 10 % ?p %
def ans11 := @new11 10 % ?p %
def ans12 := @new12 10 12 % ?p %
def ans13 := @new13 12 % ?p %
def ans14 := @new14 % ?p %
def ans15 := @new15 12 % ?p %
def ans16 := @new16 % ?p %
def ans17 := @new17 String % ?p %
def ans18 := @new18 Bool % ?p %
def ans19 := @new19 Bool 3 4 % ?p %
def ans20 := @new20 12 % ?p %
end Exported

namespace Additional
namespace Derive
universe u v
def globalValue := 6
abbrev Limit := 4
def a1 (x : Fin globalValue) (ok : True) (y : Nat) := x.val + y
def a2 (x : Fin Limit) (ok : True) (y : Nat) := x.val + y
def a3 (x : Fin (n + 1)) (ok : True) (y : Nat) := x.val + y
def a4 (x : Fin (Limit + n)) (ok : True) (y : Nat) := x.val + y
def a5 [Inhabited α] (ok : True) (y : Nat) := y
def a6 {α : Type (max u v)} (x : List α) (ok : True) (y : Nat) := x.length + y
def a7 {α : Type u} {β : Type v} (x : α × β) (ok : True) (y : Nat) := y
def a8 {α : Type} (x : α) (ok : x = x) (y : Nat) := y
def a9 (x : List α) (ok : x ≠ []) (y : Nat) := y
def a10 (xs : List α) (ok : ∀ x, x ∈ xs → x ∈ xs) (z : Nat) := z
def a11 (x : Nat) (ok : x ≤ bound) [Decidable (x ≤ bound)] (z : Nat) := z
def a12 (x : Nat) (ok : x ≤ m ∧ m < high) (z : Nat) := z
def a13 (x : Nat) (ok : x = ((a : Nat) + b)) (z : Nat) := z
def a14 (x : Nat) (ok : x = Nat.succ a) (z : Nat) := z
def a15 (x : Nat) (ok : decide (x < lim) = true) (z : Nat) := z
def a16 (x : Nat) (ok : x = if x = 4 then a else b) (z : Nat) := z
def a17 {α : Type} {p : α → Prop} (x : α) (ok : p x) (y : Nat) := y
def a18 (x : List α) (ok : True) (z : Option α) := z
def a19 (x : List (List α)) (ok : True) (z : Option β) := z
def a20 (x : Nat) (ok : x = threshold) (z : Nat) := z
end Derive
open Derive
def ans1 := @a1 % ?p %
def ans2 := @a2 % ?p %
def ans3 := @a3 4 % ?p %
def ans4 := @a4 6 % ?p %
def ans5 := @a5 Nat % ?p %
def ans6 := @a6 Nat % ?p %
def ans7 := @a7 Nat String % ?p %
def ans8 := @a8 Nat % ?p %
def ans9 := @a9 Nat % ?p %
def ans10 := @a10 Nat % ?p %
def ans11 := @a11 42 % ?p % %
def ans12 := @a12 4 8 % ?p %
def ans13 := @a13 4 8 % ?p %
def ans14 := @a14 4 % ?p %
def ans15 := @a15 4 % ?p %
def ans16 := @a16 4 8 % ?p %
def ans17 := @a17 Nat (fun _ : Nat => True) % ?p %
def ans18 := @a18 Nat % ?p %
def ans19 := @a19 Bool Nat % ?p %
def ans20 := @a20 42 % ?p %
end Additional

namespace Selections
namespace Slot
variable {n : Nat}
def slot (n : Nat) [NeZero n] (place : Nat) : Nat := place
def next (n : Nat) (_h : n > 0) (place : Nat) : Nat := place
def held (idx : Fin n) (proof : True) (place : Nat) : Nat := idx.val + place
def outer (slots : Vector Nat n) (proof : True) (place : Nat) : Nat := slots.size + place
end Slot
namespace Parcel
structure Group where
  items : Array Nat
  checksum : Nat
def route (items : Array Nat) (_ok : True) (key : Nat) := items.size + key
def move (value : Nat) (_ok : True) (key : Nat) := value + key
def lookup (m : Group × Bool) := route m.1.items ?p %
def lookup2 (m : (Group × Bool) × Nat) := route m.1.1.items ?p %
def lookup3 (m : Group × Bool) := move m.1.checksum ?p %
def lookup4 (m : (Group × Nat) × Bool) := move m.1.1.checksum ?p %
def lookup5 (m : Group × Bool) := move m.1.items.size ?p %
def lookup6 (m : Group × Bool) := move (m.1).items.size ?p %
def lookup7 (m : Group × Bool) := move m.1.items[0]! ?p %
def raw (m : Group × Bool) := @Slot.slot m.1.items.size ?p %
def raw2 (m : Group × Bool) := @Fin.ofNat m.1.items.size ?p %
def other := @Slot.slot % ?p %
def other2 := @Slot.next % ?p %
def other3 := @Slot.held 8 % ?p %
def other4 := @Slot.outer 8 % ?p %
def slotCast := @Fin.ofNat % ?p %
def intCast : Fin 8 := @Fin.intCast 8 ?p %
def bound : Fin 8 := @Fin.mk 8 % ?p
def packed : Vector Nat 2 := Vector.mk #[%,2] ?p
def literal : Vector Nat 2 := @Vector.mk Nat 2 #[1,%] ?p
def pair : Vector Nat 2 := @Vector.mk (n := 2) Nat #[%,%] ?p
def finish : String.Slice := String.Slice.mk % % % ?p
def tagged (m : String × String.Pos "" × String.Pos "") :=
  String.Slice.mk "" m.2.1 m.2.2 ?p
def tiny := @Char.mk % ?p
def index (xs : Array Nat) (a : Nat × Nat) := move (xs[a.1]'?p) ?p %
end Parcel
end Selections
"""

PARCEL = """set_option linter.unusedVariables false
open scoped BitVec
/-- Carry a constrained word. -/
def carry {w : Nat} (x : BitVec w) (_ok : True) (n : Nat) : Nat := x.toNat + n
/-- Count parcels. -/
def pack (items : List α) (_ok : True) (n : Nat) : Nat := items.length + n
/-- Transport a decision across a known equivalence. -/
def transport (a : Prop) (h : a ↔ b) [Decidable a] : Decidable b :=
  decidable_of_iff a h
/-- Validate a byte. -/
def checked : BitVec 8 := 5#'?p
/-- Record its value. -/
def total : Nat := carry 5#% ?p %
/-- Price one group. -/
def price : Nat := (@pack Nat %) ?p %
/-- Pick a decision. -/
def choice : Decidable True := @transport True (%) ?p %
"""


class ExplicitArguments(unittest.TestCase):
    def check_calls(self, read):
        previous = None
        for proof in ("sorry", "(let proofMarker : Nat := 0; sorry)"):
            code, expected = exercise(CASES, proof)
            self.assertEqual(len(expected), 225)
            report = read(code, previous)
            self.assertEqual(errors(report), expected)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertNotIn("proofMarker", json.dumps(report))
            self.assertEqual(gate(report, fail_on="error")["passed"], previous is not None)
            if previous:
                self.assertEqual(report["score"], previous["score"])
                self.assertEqual(report["comparison"]["retained"], len(previous["findings"]))
                self.assertEqual(report["comparison"]["resolved"], 0)
            previous = report

    def test_source(self):
        self.check_calls(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_compiler(self):
        self.check_calls(evaluate)

    def check_repair(self, read):
        faulty, expected = exercise(PARCEL, "sorry")
        self.assertEqual(len(expected), 6)
        first = read(faulty)
        self.assertEqual(errors(first), expected)
        self.assertFalse(gate(first, fail_on="error")["passed"])
        edited, shifted = exercise(PARCEL, "(let proofMarker : Nat := 0; sorry)")
        second = read(edited, first)
        self.assertEqual(errors(second), shifted)
        self.assertEqual(first["score"], second["score"])
        self.assertEqual(second["comparison"]["retained"], len(first["findings"]))
        self.assertTrue(gate(second, fail_on="error")["passed"])
        for kind in ("text", "json", "markdown", "html", "sarif"):
            self.assertNotIn("proofMarker", render(second, kind))
        repaired = PARCEL
        for replacement in ("8", "10", "[5, 8]", "8", "True", "(inferInstance : Decidable True)"):
            repaired = repaired.replace("%", replacement, 1)
        fixed = read(repaired.replace("?p", "sorry"), second)
        self.assertEqual(fixed["findings"], [])
        self.assertEqual(fixed["comparison"]["resolved"], 6)
        self.assertEqual(fixed["score"]["overall"], 100)
        self.assertTrue(gate(fixed, fail_on="info")["passed"])
        complete = repaired.replace("#'?p", "#'(by decide)").replace("(True) ?p", "(True) Iff.rfl")
        checks = "#guard price == 10\n#guard total == 15\n#guard checked == 5#8\n"
        final = read(complete.replace("?p", "trivial") + checks)
        self.assertEqual(final["summary"]["checks"], 3)
        self.assertEqual(final["findings"], [])

    def test_repair(self):
        self.check_repair(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_repair_compiler(self):
        self.check_repair(evaluate)

    def test_adjacent_directives(self):
        code = "def n : Nat := 3#guard false\ndef v := 0#sorry\ndef y := 0#eval 6\n"
        result = source(code)
        self.assertEqual(result["summary"]["checks"], 1)
        self.assertEqual(errors(result), [(2, 12)])
        self.assertIn("SEC005", [f["rule"] for f in result["findings"]])

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_adjacent_failed_assertion(self):
        result = evaluate("def n : Nat := 3#guard false\ndef v := 0#sorry\n")
        self.assertEqual(result["summary"]["checks"], 1)
        self.assertEqual(errors(result), [(1, 17), (2, 12)])

    def test_cross_file(self):
        api = """namespace Parcel
def read (data : Fin n) (h : True) (key : Nat) := data.val + key
def scale (xs : List α) (h : True) (key : Nat) := xs.length + key
def packed (items : BitVec w) (h : True) (key : Nat) := items.toNat + key
end Parcel
"""
        use = """import Support
open Parcel
def first := @read 8 % ?p %
def second := @scale Nat % ?p %
def third := @packed 8 5#8 ?p %
open scoped BitVec in
def fourth : BitVec 8 := 6#'?p
"""
        for proof in ["sorry", "(let proofMarker := 0; sorry)"]:
            code, expected = exercise(use, proof)
            report = assess({"Support.lean": api, "Use.lean": code})
            self.assertEqual(errors(report), expected)
            self.assertNotIn("proofMarker", json.dumps(report))
