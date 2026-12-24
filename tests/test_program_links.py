"""Use direct program references, including checked names, binders and type-directed calls."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

FRAMES = """import Lean
structure Frame where
  pixels : Nat

namespace Frame
def blank : Frame := ⟨0⟩
def add (x : Frame) (n : Nat) : Frame := ⟨x.pixels + n⟩
def next (x : Frame) : Frame := x.add 1
end Frame

def blank : Nat := 9
def add : Nat := 11
def initial : Frame := .blank
def advance (v : Frame) : Frame := v.add 2
def another (v : Frame) : Frame := (v).add 3
def first (v : Frame) : Frame := (v : Frame).next
def later : Frame :=
  let v : Frame := .blank
  v.add blank
def repeated (v : Frame) : Frame :=
  match some 4 with
  | some v => ⟨v + 1⟩
  | none => v.next

def dropShadow (x : Frame) : Nat :=
  (fun (x : Nat) => x.add 1) x.pixels
def single (x : Frame) : Frame :=
  (fun (v : Frame) => v.add 1) x
def delayed : Frame :=
  let x := Frame.blank
  x.add 5
open Frame renaming next → stepFrame in
def step (x : Frame) := stepFrame x

def registered : Lean.Name := ``Frame.blank
def unregistered : Lean.Name := `Frame.blank
def «a.b» : Nat := 6
def address : Lean.Name := ``«a.b»
def rate : Nat := 4
def renamed (rate : Nat) : Lean.Name × Nat := (``rate, rate)
def isBlank : Nat := 7
def useProof (frame : Frame) : Frame := by
  have h : isBlank = 7 := rfl
  exact frame.add 1

inductive Event where
  | read (n : Nat)
  | stop
def stop : Nat := 41
def checkEvent (e : Event) : Nat :=
  match e with
  | .stop => 0
  | .read n => n

inductive Flag where
  | «let» (num : Nat)
def extractValue (n : Nat) := n + 1
def moving (_flag : Flag) : Option Nat := do
  let _ := some (.let 4 : Flag)
  some (extractValue 1)

def many : Nat := 2
def sample (xs : List Nat) : Bool := xs.any (fun x => x > many)
def checked : Bool := decide (∃ _n ∈ [many], True)

private def privateRead (n : Nat) : Nat := n + 7
def high (n : Nat) := privateRead n
#guard initial.pixels == 0
#guard later.pixels == 9
#guard (step Frame.blank).pixels == 1
#guard (advance Frame.blank).pixels == 2
#guard registered == unregistered
#guard renamed 2 == (`rate, 2)
#guard checkEvent .stop == 0
#guard sample [3]
#guard checked
#guard high 2 == 9
"""

EXPECTED = {
    "Frame": [],
    "Frame.blank": ["Frame"],
    "Frame.add": ["Frame"],
    "Frame.next": ["Frame", "Frame.add"],
    "initial": ["Frame", "Frame.blank"],
    "advance": ["Frame", "Frame.add"],
    "another": ["Frame", "Frame.add"],
    "first": ["Frame", "Frame.next"],
    "later": ["Frame", "Frame.add", "Frame.blank", "blank"],
    "repeated": ["Frame", "Frame.next"],
    "dropShadow": ["Frame"],
    "single": ["Frame", "Frame.add"],
    "step": ["Frame", "Frame.next"],
    "registered": ["Frame.blank"],
    "unregistered": [],
    "address": ["«a.b»"],
    "renamed": ["rate"],
    "useProof": ["Frame", "Frame.add"],
    "Event": [],
    "checkEvent": ["Event"],
    "moving": ["Flag", "extractValue"],
    "sample": ["many"],
    "checked": ["many"],
    "high": ["privateRead"],
}


class ProgramLinks(unittest.TestCase):
    def confirm(self, report):
        errors = [f["message"] for f in report["findings"] if f["severity"] == "error"]
        self.assertEqual(errors, [])
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        rows = report["files"][0]["declarations"]
        refs = {u["name"]: u["references"] for u in rows}
        for name, expected in EXPECTED.items():
            with self.subTest(name=name):
                self.assertEqual(refs[name], expected)
        return refs

    def test_written_receiver_types(self):
        self.confirm(assess({"Frames.lean": FRAMES}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_elaborated_references(self):
        refs = self.confirm(evaluate(FRAMES))
        self.assertEqual(refs["delayed"], ["Frame", "Frame.add", "Frame.blank"])
