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


METHODS = """import Lean

namespace Lean.Name
def framesCost (n : Name) : Nat := n.toString.length
def costPlus (n : Name) : Nat := n.framesCost + 1
end Lean.Name

structure Sample where
  n : Nat
namespace Sample
def zero : Sample := ⟨0⟩
def pad (s : Sample) : Sample := ⟨s.n + 1⟩
def twice (s : Sample) : Sample := s.pad.pad
def cost (s : Sample) : Nat := s.n
def after (s : Sample) : Nat := s.pad.cost
def inGroup (s : Sample) : Nat := (s.pad).cost
def selected (s : Sample) : Sample :=
  if s.n > 0 then .pad s else .zero
def byKind (s : Sample) (q : Bool) : Sample :=
  match q with
  | true => .pad s
  | false => .zero
def fromChain (s : Sample) : Nat :=
  let copy := s.pad
  copy.cost
def measured (s : @& Sample) : Nat := s.cost
def plain (k : Nat) : Sample := ⟨k⟩
def direct (s : Sample) : Sample := s
def nested (s : Sample) : Nat := (direct s).cost
def literal : Nat := (plain 6).cost
end Sample

def spare : Option Nat := some 3
def pay (x : Nat) (done : Nat → Option Nat) := done (x + 4)
def pick (k : Nat) : Option Nat := some k
def useNext (n : Nat) : Option Nat := do
  let next := n + 4
  unless n == next do return ← pick n
  return next
def nextFee (n : Nat) : Option Nat := do
  let next := n + 4
  unless n == next do
    return ← spare
  return next
def ifFree (n : Option Nat) : Option Nat := do
  let some k := n | spare
  pay k fun amount => some amount
def ifFull (n : Option Nat) : Option Nat := do
  let some k := n | return 2
  pay k fun amount => some amount

def reset (s : Sample) : Sample :=
  let _ : Option Sample := if s.n == 0 then .none else .some s
  s
def shadow (s : Sample) : Nat :=
  let inner (s : Nat) := s + 1
  inner s.n
#guard Lean.Name.costPlus `foo == 4
#guard (Sample.twice .zero).n == 2
#guard Sample.after .zero == 1
#guard Sample.inGroup .zero == 1
#guard (Sample.selected .zero).n == 0
#guard (Sample.byKind .zero true).n == 1
#guard Sample.fromChain .zero == 1
#guard Sample.measured .zero == 0
#guard Sample.nested .zero == 0
#guard Sample.literal == 6
#guard useNext 5 == some 5
#guard nextFee 7 == some 3
#guard ifFree none == some 3
#guard ifFree (some 8) == some 12
#guard ifFull none == some 2
#guard ifFull (some 5) == some 9
"""


class MethodCalls(unittest.TestCase):
    def confirm(self, report):
        errors = [f["message"] for f in report["findings"] if f["severity"] == "error"]
        self.assertEqual(errors, [])
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        refs = {u["name"]: u["references"] for u in report["files"][0]["declarations"]}
        sample = {
            "twice": ["pad"],
            "after": ["cost", "pad"],
            "inGroup": ["cost", "pad"],
            "selected": ["pad", "zero"],
            "byKind": ["pad", "zero"],
            "fromChain": ["cost", "pad"],
            "measured": ["cost"],
            "nested": ["cost", "direct"],
        }
        for name, expected in sample.items():
            with self.subTest(name=name):
                self.assertEqual(
                    refs["Sample." + name], ["Sample"] + ["Sample." + t for t in expected]
                )
        for name, expected in {
            "Sample.literal": ["Sample.cost", "Sample.plain"],
            "Lean.Name.costPlus": ["Lean.Name.framesCost"],
            "ifFree": ["pay", "spare"],
            "ifFull": ["pay"],
            "useNext": ["pick"],
            "nextFee": ["spare"],
            "reset": ["Sample"],
            "shadow": ["Sample"],
        }.items():
            with self.subTest(name=name):
                self.assertEqual(refs[name], expected)

    def test_source_relative_and_chained_methods(self):
        self.confirm(assess({"Choices.lean": METHODS}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean_relative_and_chained_methods(self):
        self.confirm(evaluate(METHODS))


BORROWED = """def read (xs : @& Array Nat) (i : USize) (h : i.toNat < xs.size) : Nat :=
  xs.uget i h

def evidence (xs : @& Array Nat) (i : USize) : Nat :=
  xs.uget i sorry

def running (xs : @& Array Nat) (i : USize) : Nat :=
  xs.uget (sorry : USize) sorry

def withProof (xs : @& Array Nat) (i : USize) : Nat :=
  xs.uget i (by sorry)

def held (xs : @& Array Nat) (i : USize) : Nat :=
  xs.uget i (by exact sorry)

#guard read #[7, 12] 1 (by decide) == 12
"""


class BorrowedArguments(unittest.TestCase):
    def check(self, result):
        errors = [(f["line"], f["rule"]) for f in result["findings"] if f["severity"] == "error"]
        self.assertEqual(errors, [(8, "COR001")])
        self.assertEqual(result["summary"]["checks"], 1)
        self.assertFalse(result["summary"].get("unconfirmed_checks"))
        self.assertEqual(
            result["files"][0]["embedded_ranges"],
            [
                [2, 13, 2, 14],
                [5, 13, 5, 18],
                [8, 27, 8, 32],
                [11, 13, 11, 23],
                [14, 13, 14, 29],
                [16, 24, 16, 35],
            ],
        )

    def test_bound_witnesses_survive_borrow_annotation(self):
        self.check(assess({"Borrow.lean": BORROWED}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler_agreement_on_bounds_and_data(self):
        self.check(evaluate(BORROWED))


WITNESSES = ("True.intro", "(True.intro)", ".intro", "trivial", "(by trivial)", "sorry", "(sorry)")


def passes():
    lines = [
        "structure Pass where",
        "  serial : Nat",
        "def Pass.sign (p : Pass) (_h : True) : Pass := p",
        "def Pass.valid (p : Pass) (_h : True) (n : Nat) : Pass := ⟨p.serial + n⟩",
        "def Pass.value (p : Pass) : Nat := p.serial",
    ]
    expected = {}
    for i, proof in enumerate(WITNESSES):
        calls = [
            ("sign", f"p.sign {proof}"),
            ("valid", f"p.valid {proof} 1"),
            ("valid", f"Pass.valid p {proof} 2"),
        ]
        for j, (method, call) in enumerate(calls):
            name = f"p{i}_{j}"
            lines.extend(
                [
                    f"def {name} (p : Pass) : Nat := ({call}).value",
                    f"#guard {name} ⟨13⟩ == {13 + j}",
                ]
            )
            expected[name] = ["Pass", f"Pass.{method}", "Pass.value"]
    return "\n".join(lines) + "\n", expected


class ProofArguments(unittest.TestCase):
    def compare(self, reader):
        text, links = passes()
        report = reader(text)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])
        self.assertFalse([f["rule"] for f in report["findings"] if f["severity"] == "error"])
        actual = {r["name"]: r["references"] for r in report["files"][0]["declarations"]}
        self.assertEqual({name: actual[name] for name in links}, links)

    def test_witness_positions(self):
        self.compare(lambda text: assess({"Admissions.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.compare(evaluate)
