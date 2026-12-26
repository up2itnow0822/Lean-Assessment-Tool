"""Error gates must count a missing array bound separately from the body."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

INDICES = """def stamp := 8
def limit (n : Nat) (_ok : True := True.intro) := n + 1
def edge1 (i : Fin (limit (n := sorry))) := i.val
def edge2 (i : Fin (limit (n := by exact sorry))) := i.val
def edge3 (i : Fin (limit (n := 1 + sorry))) := i.val
def edge4 (i : Fin (limit (n := if true then sorry else 3))) := i.val
def edge5 (i : Fin (limit (n := let x : Nat := sorry; x))) := i.val
def edge6 (i : Fin (limit (n := Nat.succ sorry))) := i.val
def edge7 (i : Fin (limit (n := Nat.add 1 sorry))) := i.val
def edge8 (i : Fin (limit (n := Nat.max 1 sorry))) := i.val
def edge9 (i : Fin (limit (n := some sorry |>.getD 2))) := i.val
def edge10 (i : Fin (limit (n := (some sorry).getD 2))) := i.val
def edge11 (i : Fin (limit (n := (by exact 1 + sorry)))) := i.val
def edge12 (i : Fin (limit (n := ((by exact sorry) + 1)))) := i.val
def edge13 (i : Fin (limit (n := 1 + (by exact sorry)))) := i.val
def edge14 (i : Fin (limit (n := id sorry))) := i.val
def edge15 (i : Fin (limit (n := id (a := sorry)))) := i.val
def edge16 (i : Fin (limit (n := sorry |> id))) := i.val
def edge17 (i : Fin (limit (n := let x := sorry; x))) := i.val
def edge18 (i : Fin (limit (n := by let x := 3; exact x + sorry))) := i.val
def edge19 (i : Fin (limit (n := by exact Nat.add 1 sorry))) := i.val
def edge20 (i : Fin (limit (n := by exact Nat.succ sorry))) := i.val
def edge21 (i : Fin (limit (n := 1) (_ok := (let _privateNote := stamp; sorry)))) := i.val
def edge22 (i : Fin (limit (n := sorry) (_ok := (let _privateNote := stamp; sorry)))) := i.val
def edge23 (i : Fin (limit (_ok := (let _privateNote := stamp; sorry)) (n := sorry))) := i.val
def edge24 (i : Fin (limit (_ok := (let _privateNote := stamp; sorry)) (n := 3))) := i.val
def edge25 (i : Fin (n := Nat.add 1 sorry)) := i.val
def edge26 (i : Fin (n := Nat.max 1 sorry)) := i.val
def edge27 (i : Fin (n := Nat.succ sorry)) := i.val
def edge28 (i : Fin (n := sorry)) := i.val
def edge29 (n : Nat) (_h : n < Nat.add 1 sorry) := n
def edge30 (n : Nat) (_h : n < Nat.max 1 sorry) := n
def edge31 (n : Nat) (_h : n < Nat.succ sorry) := n
def edge32 (n : Nat) (_h : n < sorry) := n
def edge33 (n : Nat) (_h : n < (by exact Nat.add 1 sorry)) := n
def edge34 (n : Nat) (_h : n < (by exact Nat.max 1 sorry)) := n
def edge35 (n : Nat) (_h : n < (by exact Nat.succ sorry)) := n
def edge36 (n : Nat) (_h : n < (by exact sorry)) := n
"""

SCALARS = """def stamp := 4
def current (i : Fin (n := Nat.add 1 sorry)) := i.val
def previous (i : Fin (n := Nat.sub 5 sorry)) := i.val
def total (i : Fin (n := Nat.mul 3 sorry)) := i.val
def floorValue (i : Fin (n := Nat.min 4 sorry)) := i.val
def ceilingValue (i : Fin (n := Nat.max 2 sorry)) := i.val
def next (i : Fin (n := Nat.succ sorry)) := i.val
def last (i : Fin (n := Nat.pred sorry)) := i.val
def quotient (i : Fin (n := Nat.div 8 sorry)) := i.val
def remaining (i : Fin (n := Nat.mod 8 sorry)) := i.val
def attenuation (i : Fin (n := Nat.pow 2 sorry)) := i.val
def booked (i : Fin (n := @Nat.add 1 sorry)) := i.val
def sale (i : Fin (n := _root_.Nat.add 1 sorry)) := i.val
def each (xs : Vector Nat (n := Nat.add 1 sorry)) := xs.size
def loaded (xs : Vector (n := Nat.add 1 sorry) (α := Nat)) := xs.size
namespace Twin
def Nat.add (n : Nat) (_approved : True) : Nat := n + 1
def first (i : Fin (n := Nat.add 1 (let _privateNote := stamp; sorry))) := i.val
def second (i : Fin (n := Nat.add 1 (by let _privateNote := stamp; exact sorry))) := i.val
def third (i : Fin (n := _root_.Nat.add 1 sorry)) := i.val
def fourth (i : Fin (n := Nat.add sorry (let _privateNote := stamp; sorry))) := i.val
#guard first ⟨1, by decide⟩ == 1
#guard second ⟨1, by decide⟩ == 1
end Twin
"""

TERMS = """def sample0 (i : Fin ((some 2).getD sorry)) := i.val
def sample1 (i : Fin ((none : Option Nat).getD sorry)) := i.val
def sample2 (i : Fin (Option.getD (some 2) sorry)) := i.val
def sample3 (i : Fin (List.headD [2] sorry)) := i.val
def sample4 (i : Fin (List.getD [2] 0 sorry)) := i.val
def sample5 (i : Fin (Array.getD #[2] 0 sorry)) := i.val
def sample6 (i : Fin ([2].headD sorry)) := i.val
def sample7 (i : Fin ([2].getD 0 sorry)) := i.val
def sample8 (i : Fin (#[2].getD 0 sorry)) := i.val
def sample9 (i : Fin ([sorry].headD 1)) := i.val
def sample10 (i : Fin ((some sorry : Option Nat).getD 1)) := i.val
def sample11 (i : Fin ((Nat.add 1) sorry)) := i.val
def sample12 (i : Fin ((@Nat.add 1) sorry)) := i.val
def sample13 (i : Fin ((@Nat.add) 1 sorry)) := i.val
def sample14 (i : Fin ((id (Nat.add 1)) sorry)) := i.val
def sample15 (i : Fin ((id Nat.add) 1 sorry)) := i.val
def sample16 (i : Fin (id (Nat.add 1) sorry)) := i.val
def sample17 (i : Fin (sorry |> Nat.succ)) := i.val
def sample18 (i : Fin (sorry |> Nat.add 1)) := i.val
def sample19 (i : Fin (Nat.succ <| sorry)) := i.val
def sample20 (i : Fin ((· + 1) sorry)) := i.val
def sample21 (i : Fin ((fun n : Nat => n + 1) sorry)) := i.val
def sample22 (i : Fin (let f := Nat.add 1; f sorry)) := i.val
def sample23 (i : Fin (let f := Nat.add; f 1 sorry)) := i.val
def sample24 (i : Fin (let f := fun (p : True) (n : Nat) => n; f True.intro sorry)) := i.val
def sample25 (i : Fin (let f := fun (n : Nat) => n + 1; f sorry)) := i.val
def sample26 (i : Fin (if true then Nat.add 1 sorry else 3)) := i.val
def sample27 (i : Fin ((let n := Nat.add 1 sorry; n))) := i.val
def sample28 (i : Fin (by exact Nat.add 1 (by exact sorry))) := i.val
def sample29 (i : Fin (Nat.add (id sorry) 3)) := i.val
def sample30 (i : Fin (Nat.add (let n := sorry; n) 3)) := i.val
def sample31 (i : Fin (Nat.add ((fun x => x) sorry) 3)) := i.val
def sample32 (i : Fin (Nat.add (show Nat from sorry) 3)) := i.val
def sample33 (i : Fin (Nat.add (if true then sorry else 3) 3)) := i.val
def sample34 (i : Fin (Nat.add (match true with | true => sorry | false => 3) 3)) := i.val
def sample35 (i : Fin (Nat.add (by exact id sorry) 3)) := i.val
def sample36 (i : Fin (by let x : Nat := sorry; exact x)) := i.val
def sample37 (i : Fin (let f := (· + 1); f sorry)) := i.val
def sample38 (i : Fin ((Nat.add · ·) 1 sorry)) := i.val
def sample39 (i : Fin ((· + ·) 1 sorry)) := i.val
def sample40 (i : Fin ((· + ·) sorry 1)) := i.val
def sample41 (i : Fin ((· * 2) sorry)) := i.val
def sample42 (i : Fin ((Nat.add 1 ·) sorry)) := i.val
def sample43 (i : Fin (let f := (Nat.add 1 ·); f sorry)) := i.val
"""

SECTIONS = """def marker := 3
def left (_receipt : True) (value : Nat) : Nat := value + 2
def right (value : Nat) (_receipt : True) : Nat := value + 2
def pre (i : Fin ((left · ·) (let _hidden := marker; sorry) sorry)) := i.val
def post (i : Fin ((right · ·) sorry (let _hidden := marker; sorry))) := i.val
def savedPre (i : Fin (let f := (left · ·); f (let _hidden := marker; sorry) sorry)) := i.val
def savedPost (i : Fin (let f := (right · ·); f sorry (let _hidden := marker; sorry))) := i.val
def explicitPre (i : Fin ((left · 3) (let _hidden := marker; sorry))) := i.val
def explicitPost (i : Fin ((right 3 ·) (let _hidden := marker; sorry))) := i.val
def before := (left · ·) (let _hidden := marker; sorry) sorry
def after := (right · ·) sorry (let _hidden := marker; sorry)
def savedBefore := let f := (left · ·); f (let _hidden := marker; sorry) sorry
def savedAfter := let f := (right · ·); f sorry (let _hidden := marker; sorry)
def one := (left · 3) (let _hidden := marker; sorry)
def two := (right 3 ·) (let _hidden := marker; sorry)
#guard one == 5
#guard two == 5
"""

SEAT = """def fare (i : Fin (n := Nat.add 1 8)) : Nat :=
  i.val + sorry
"""


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


def expected(text, ignored, right):
    return [
        (number, (line.rindex if number in right else line.index)("sorry") + 1)
        for number, line in enumerate(text.splitlines(), 1)
        if "sorry" in line and number not in ignored
    ]


def repair(text, positions):
    lines = text.splitlines()
    for number, column in positions:
        i = column - 1
        row = lines[number - 1]
        assert row[i : i + 5] == "sorry"
        lines[number - 1] = row[:i] + "3" + row[i + 5 :]
    return "\n".join(lines) + "\n"


class IndexValues(unittest.TestCase):
    def check(self, read):
        for text, ignored, right, count in [
            (INDICES, {23, 26}, {25}, 34),
            (SCALARS, {18, 19}, set(), 16),
            (TERMS, set(), set(), 44),
            (SECTIONS, {8, 9, 14, 15}, {4, 6, 10, 12}, 8),
        ]:
            with self.subTest(example=text.splitlines()[0]):
                sites = expected(text, ignored, right)
                self.assertEqual(len(sites), count)
                report = read(text)
                self.assertEqual(locations(report), sites)
                self.assertFalse(gate(report, fail_on="error")["passed"])
                repaired = read(repair(text, sites), baseline=report)
                self.assertEqual(locations(repaired), [])
                self.assertTrue(gate(repaired, fail_on="error")["passed"])
                self.check_privacy(report)
                self.check_privacy(repaired)
        self.check_regression(read)

    def check_privacy(self, item):
        for links in references(item).values():
            self.assertFalse({"marker", "stamp"}.intersection(links))
        for format in ("html", "json", "text", "markdown", "sarif"):
            result = render(item, format)
            for private in ("_privateNote", "_hidden"):
                self.assertNotIn(private, result)

    def check_regression(self, read):
        before = read(SEAT)
        self.assertEqual(locations(before), [(2, 11)])
        for rhs, column in [("Nat.add 1 sorry", 35), ("1 + sorry", 29)]:
            report = read(SEAT.replace("Nat.add 1 8", rhs), baseline=before)
            self.assertEqual(locations(report), [(1, column), (2, 11)])
            states = [f["state"] for f in report["findings"] if f["severity"] == "error"]
            self.assertEqual(states, ["new", "retained"])
            self.assertFalse(gate(report, fail_on="error")["passed"])

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
