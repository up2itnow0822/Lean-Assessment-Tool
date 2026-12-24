"""An expression's local namespace and type decide what its identifiers mean."""

import shutil
import unittest

from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import assert_inputs
from .test_operations import op_rows
from .test_recursive_blocks import source

READS = """import Std.Data.HashMap.Basic
def stock : Std.HashMap Nat Nat := ∅
def one := open Std.HashMap in get stock % ?p
def two := open Std.HashMap (get) in get stock % ?p
def three := open Std.HashMap renaming get → read in read stock % ?p
def paired := (open Std.HashMap in get stock % ?p, open Std.HashMap in get stock % ?p)
def nested := open Std in open HashMap in get stock % ?p
def more :=
  open Std.HashMap in
    get stock % ?p
"""

PROOF = """import Std.Data.HashMap.Basic
/-- Fetch the item at a known key. -/
def read (m : Std.HashMap Nat Nat) (h : 3 ∈ m) : Nat :=
  open Std.HashMap in get m 3 h
"""

LABELS = """def unused := open IO.Process (run) in 0
def renamed := open IO.FS renaming removeFile → task in 0
def saved := open IO.FS renaming removeFile → task in task
def repeated := open IO.Process (run) in run
def pair := (open IO.FS in removeFile, open IO.Process in output)
def nextPair := (open IO.Process in spawn, 1)
def localMatch (q : Nat := match some 7 with | some sorryAx => sorryAx | _ => 0) := q
open IO.Process
def localRun (q : Nat := match some 3 with | some run => run | _ => 0) := q
def outside (q : Nat := 5) := (q, run)
#guard unused == 0
#guard renamed == 0
#guard localMatch == 7
#guard localRun == 3
"""

FIELDS = """structure Parcel where
  head! : Nat
  get! : Nat
def p : Parcel := ⟨3, 4⟩
def globalRead := p.get! + (p).head!
def projection (q : Parcel) := (q : Parcel).get! + (q).head!
def localRead := let q : Parcel := p; q.head! + q.get!
def callable := (fun (q : Parcel) => q.get!) p
def select : Parcel → Nat
  | q => q.get!
def first (q : Parcel) := (q.head!, let q : List Nat := [6]; q.head!)
def second (q : List Nat) := (q.head!, let q : Parcel := p; q.head!)
def third (q : List Nat) := (q.head!, (fun (q : Parcel) => q.head!) p)
def fourth (q : Parcel) := (q.head!, (fun (q : List Nat) => q.head!) [6])
def fifth (q : List Nat) := (q : List Nat).head!
inductive Tag where
  | get!
  | head!
def a : Tag := .get!
def b := Tag.head!
#guard globalRead == 7
#guard projection p == 7
#guard localRead == 7
#guard callable == 4
#guard select p == 4
#guard first p == (3, 6)
#guard second [6] == (6, 3)
#guard third [6] == (6, 3)
#guard fourth p == (3, 6)
#guard fifth [6] == 6
namespace Fields
def get! (x : Option Nat) := x |>.get!
def head! (x : Array (List Nat)) (h : 0 < x.size) := x[0].head!
#guard get! (some 5) == 5
#guard head! #[[6]] (by decide) == 6
end Fields
"""


class TermScopes(unittest.TestCase):
    def check_inputs(self, read):
        assert_inputs(self, read, READS, 7, 7)
        before = read(PROOF)
        after = read(PROOF.replace("get m 3 h", "get m 3 sorry"), before)
        self.assertEqual(before["score"]["overall"], 100)
        self.assertEqual(after["score"], before["score"])
        self.assertEqual(after["comparison"]["new"], 0)
        self.assertTrue(gate(after, fail_on="error")["passed"])

    def check_uses(self, read, evidence):
        labels = read(LABELS)
        self.assertEqual(labels["summary"]["checks"], 4)
        self.assertTrue(gate(labels, fail_on="error")["passed"])
        want = [
            (3, "task", "SEC007"),
            (4, "run", "SEC004"),
            (5, "removeFile", "SEC007"),
            (5, "output", "SEC004"),
            (6, "spawn", "SEC004"),
            (10, "run", "SEC004"),
        ]
        self.assertCountEqual(
            [(r["line"], r["column"], r["rule"], r["evidence"]) for r in op_rows(labels)],
            [
                (i, LABELS.splitlines()[i - 1].rindex(word) + 1, code, evidence)
                for i, word, code in want
            ],
        )
        fields = read(FIELDS)
        self.assertEqual(fields["summary"]["checks"], 12)
        self.assertTrue(gate(fields, fail_on="error")["passed"])
        self.assertCountEqual(
            [(r["line"], r["column"], r["rule"], r["evidence"]) for r in op_rows(fields)],
            [
                (11, 62, "COR003", evidence),
                (12, 31, "COR003", evidence),
                (13, 30, "COR003", evidence),
                (14, 61, "COR003", evidence),
                (15, 44, "COR003", evidence),
                (32, 35, "COR003", evidence),
                (33, 59, "COR003", evidence),
            ],
        )

    def test_source_inputs(self):
        self.check_inputs(source)

    def test_source_references(self):
        self.check_uses(source, "source")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean_inputs(self):
        self.check_inputs(evaluate)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean_references(self):
        self.check_uses(evaluate, "compiler")


DEFAULTS = """import Std.Data.HashMap.Basic
def a (m : Std.HashMap Nat Nat) (n : Nat := m.get 0 ?p) : Nat := n
def b (m : Std.HashMap Nat Nat) (n : Nat := Std.HashMap.get m 0 ?p) : Nat := n
def c (m : Std.HashMap Nat Nat) (n : Nat := open Std.HashMap in get m 0 ?p) : Nat := n
def d (m : Std.HashMap Nat Nat) (n : Nat := m.get % ?p) : Nat := n
def e (m : Std.HashMap Nat Nat) (n : Nat := Std.HashMap.get m % ?p) : Nat := n
def f (m : Std.HashMap Nat Nat) (n : Nat := open Std.HashMap in get m % ?p) : Nat := n
def g (m : Std.HashMap Nat Nat) (n : Nat := (m).get % ?p) : Nat := n
def h (m : Std.HashMap Nat Nat) (n : Nat := m.get (h := ?p) (a := %)) : Nat := n
def check (n : Nat := %) (_ok : True := ?p) : Nat := n
"""

READ_DEFAULT = """import Std.Data.HashMap.Basic
/-- Look up a default count. -/
def count (m : Std.HashMap Nat Nat) (h : 3 ∈ m)
    (n : Nat := Std.HashMap.get m 3 h) : Nat := n
"""

REFERENCES = """structure Parcel where
  head! : Nat
def one (xs : List Nat) (n : Nat := xs.head!) : Nat := n
def two (xs : List Nat) (n : Nat := (xs).head!) : Nat := n
def three (xs : List Nat) (n : Nat := (xs : List Nat).head!) : Nat := n
def four (xs : Parcel) (n : Nat := xs.head!) : Nat := n
def five (xs : Parcel) (n : Nat := (xs).head!) : Nat := n
def six (xs : Parcel) (n : Nat := (xs : Parcel).head!) : Nat := n
def task (action := open IO.Process renaming run → go in go) := action
def hidden (n := open IO.Process renaming run → go in 0) := n
open IO.Process
def early (action := run) (run : Nat := 3) := (action, run)
def late (run : Nat := 3) (n := run) := n
#guard one [4] == 4
#guard two [5] == 5
#guard three [6] == 6
#guard four ⟨4⟩ == 4
#guard five ⟨5⟩ == 5
#guard six ⟨6⟩ == 6
#guard hidden == 0
#guard late == 3
"""


class DefaultTerms(unittest.TestCase):
    def check_inputs(self, read):
        assert_inputs(self, read, DEFAULTS, 6, 9)
        before = read(READ_DEFAULT)
        after = read(READ_DEFAULT.replace("m 3 h", "m 3 sorry"), before)
        self.assertEqual(before["score"]["overall"], 100)
        self.assertEqual(after["score"], before["score"])
        self.assertEqual(after["comparison"]["new"], 0)
        self.assertTrue(gate(after, fail_on="error")["passed"])

    def check_names(self, read, evidence):
        report = read(REFERENCES)
        self.assertEqual(report["summary"]["checks"], 8)
        self.assertTrue(gate(report, fail_on="error")["passed"])
        self.assertCountEqual(
            [(r["line"], r["column"], r["rule"], r["evidence"]) for r in op_rows(report)],
            [
                (3, 37, "COR003", evidence),
                (4, 42, "COR003", evidence),
                (5, 55, "COR003", evidence),
                (9, REFERENCES.splitlines()[8].rindex("go") + 1, "SEC004", evidence),
                (12, REFERENCES.splitlines()[11].index("run") + 1, "SEC004", evidence),
            ],
        )

    def test_source(self):
        self.check_inputs(source)
        self.check_names(source, "source")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_inputs(evaluate)
        self.check_names(evaluate, "compiler")
