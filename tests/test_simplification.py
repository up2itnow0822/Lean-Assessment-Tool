"""Require proposed simplifications to respect the referenced values and effects."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate

LOCATION = """def check (discount : Bool) : Bool :=
  if discount
  then true
  else false

def same (flag : Bool) : Nat :=
  if flag
  then 3
  else 3
"""

PROGRAM = """def plain (price : Nat) : Nat := id price
def explicit (n : Nat) : Nat := _root_.id n
def receipt (id : Nat → Nat) (n : Nat) : Nat := id n
section
variable (id : Nat → Nat)
def job (n : Nat) : Nat := id n
end
namespace Print
def id (n : Nat) : Nat := n + 5
def extra (n : Nat) : Nat := id n
def true : Nat := 13
def false : Nat := 17
def rate (b : Bool) : Nat := if b then true else false
def standard (b : Bool) : Bool := if b then Bool.true else _root_.Bool.false
end Print
def price (b : Bool) (true false : Nat) : Nat := if b then true else false
def localRate (b : Bool) : Nat :=
  let true := 3
  let false := 5
  if b then true else false
def branch (a b : Bool) : Bool :=
  if a then
    if b then true else false
  else false
def repeatRate (a b : Bool) : Nat :=
  if a then
    if b then 53 else 53
  else 0
def fromCondition (a : Bool) : Nat :=
  if (if a then true else false)
  then 53 else 53
def base : StateM Nat Nat := pure 9
def counted : StateM Nat Nat := do
  if (← modifyGet fun n => (n == 0, n + 1)) then base else base
def untouched : StateM Nat Nat := do
  if (<- modifyGet fun n => (n == 0, n + 1)) then base else base
def withWitness (n : Nat) : Nat := if _h : n > 0 then n else n
def fallback (x : Option Nat) (n : Nat) : Nat :=
  if let some n := x then n else n
#guard plain 7 == 7
#guard explicit 4 == 4
#guard receipt (· + 100) 6 == 106
#guard job (· + 500) 18 == 518
#guard Print.extra 17 == 22
#guard Print.rate true == 13
#guard Print.rate false == 17
#guard Print.standard true
#guard !Print.standard false
#guard price true 11 21 == 11
#guard price false 11 21 == 21
#guard localRate true == 3
#guard localRate false == 5
#guard branch true true
#guard !branch true false
#guard !branch false true
#guard repeatRate true false == 53
#guard repeatRate false true == 0
#guard fromCondition false == 53
#guard (counted.run 2).2 == 3
#guard (untouched.run 5).2 == 6
#guard (base.run 2).2 == 2
#guard withWitness 11 == 11
#guard fallback (some 2) 7 == 2
#guard fallback none 7 == 7
"""


ACTIONS = """/-- Display the base fee. -/
def accountRate (rush : Bool) : Nat :=
  if (bif rush then true else false)
  then 50 else 30
/-- Both tests can be simplified. -/
def unchangedRate (rush : Bool) : Nat :=
  if (bif rush then true else false)
  then 73 else 73
/-- Only the outer expression has identical results. -/
def flatRate (rush : Bool) : Nat :=
  if (bif rush then false else true)
  then 81 else 81
/-- Both branches agree at the inner test. -/
def sameChoice (rush : Bool) : Nat :=
  bif (if rush then true else false)
  then 30 else 30

/-- Increment the log counter. -/
def tick : StateM Nat Unit := modify (· + 1)
/-- Use a second tick for a late job. -/
def inlineTicks (early : Bool) : StateM Nat Unit := do
  if early then tick else tick; tick
/-- Use a second tick for a late job. -/
def separateTicks (early : Bool) : StateM Nat Unit := do
  if early then
    tick
  else
    tick; tick
/-- Use a second tick for a late job. -/
def blockTicks (early : Bool) : StateM Nat Unit := do
  if early then tick else
    tick; tick
/-- Preserve a single tick. -/
def shortTicks (early : Bool) : StateM Nat Unit := do
  if early then tick else tick
/-- Combine counts without changing state. -/
def later (early : Bool) : Nat :=
  let manual := if early then 1 else 1; manual + 1

#guard accountRate true == 50
#guard accountRate false == 30
#guard unchangedRate true == 73
#guard unchangedRate false == 73
#guard flatRate true == 81
#guard flatRate false == 81
#guard sameChoice true == 30
#guard sameChoice false == 30
#guard ((inlineTicks true).run 2).2 == 3
#guard ((inlineTicks false).run 2).2 == 4
#guard ((separateTicks true).run 2).2 == 3
#guard ((separateTicks false).run 2).2 == 4
#guard ((blockTicks true).run 2).2 == 3
#guard ((blockTicks false).run 2).2 == 4
#guard ((shortTicks true).run 2).2 == 3
#guard ((shortTicks false).run 2).2 == 3
#guard later true == 2
#guard later false == 2
"""


def source(text: str) -> dict:
    return assess({"Readings.lean": text})


def hints(report):
    return [d for d in report["findings"] if d["rule"] in {"CON001", "CON005", "CON006"}]


class SimplificationTests(unittest.TestCase):
    def test_expression_location_and_previous_fingerprints(self):
        # Frozen against v1.15 before moving the display location from then to if.
        expected = [
            ("CON001", 2, "650a88939aa3a084dc6f730fd59d312e"),
            ("CON005", 7, "f09a414b91df36498189d93085d9bd59"),
        ]
        r = source(LOCATION)
        self.assertEqual([(d["rule"], d["line"], d["fingerprint"]) for d in hints(r)], expected)
        for d in hints(r):
            self.assertEqual((d["column"], d["end_column"]), (3, 5))
            self.assertTrue(d["excerpt"].startswith("if "))
        sarif = json.loads(render(r, "sarif"))
        for item in sarif["runs"][0]["results"]:
            if item["ruleId"] in {"CON001", "CON005"}:
                region = item["locations"][0]["physicalLocation"]["region"]
                self.assertIn(region["startLine"], {2, 7})
                self.assertEqual((region["startColumn"], region["endColumn"]), (3, 5))

    def check_values(self, r):
        self.assertEqual([d["rule"] for d in r["findings"] if d["severity"] == "error"], [])
        self.assertEqual(r["summary"]["checks"], 25)
        rows = hints(r)
        self.assertCountEqual(
            [(d["rule"], d["declaration"]) for d in rows],
            [
                ("CON006", "plain"),
                ("CON006", "explicit"),
                ("CON001", "Print.standard"),
                ("CON001", "branch"),
                ("CON005", "repeatRate"),
                ("CON001", "fromCondition"),
                ("CON005", "fromCondition"),
            ],
        )
        for d in rows:
            text = PROGRAM.splitlines()[d["line"] - 1][d["column"] - 1 : d["end_column"] - 1]
            self.assertIn(text, {"id", "_root_.id"} if d["rule"] == "CON006" else {"if"})
        both = {d["rule"]: d["column"] for d in rows if d["declaration"] == "fromCondition"}
        self.assertEqual(both, {"CON001": 7, "CON005": 3})

    def check_actions(self, read):
        r = read(ACTIONS)
        self.assertEqual(r["summary"]["checks"], 18)
        self.assertFalse([d for d in r["findings"] if d["severity"] == "error"])
        rows = [(d["rule"], d["line"], d["column"], d["end_column"]) for d in hints(r)]
        self.assertEqual(
            rows,
            [
                ("CON001", 3, 7, 10),
                ("CON005", 7, 3, 5),
                ("CON001", 7, 7, 10),
                ("CON005", 11, 3, 5),
                ("CON005", 15, 3, 6),
                ("CON001", 15, 8, 10),
                ("CON005", 35, 3, 5),
                ("CON005", 38, 17, 19),
            ],
        )
        self.assertEqual([d["decisions"] for d in r["files"][0]["declarations"][:4]], [2] * 4)

    def test_source_values(self):
        self.check_values(source(PROGRAM))
        self.check_actions(source)

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_compiler_values(self):
        self.check_values(evaluate(PROGRAM))
        self.check_actions(evaluate)

    def test_proof_edits_keep_nested_targets_stable(self):
        code = """def select (b : Bool) : Bool :=
  open Bool renaming true → accepted, false → rejected in
  if b then accepted else rejected
def choice (a b : Bool) : Bool × Nat :=
  (if a then true else false, if b then 3 else 3)
"""
        proof = "theorem neutral (b : Bool) : (if b then true else false) = b := "
        r = source(proof + "by cases b <;> rfl\n" + code)
        edited = proof + "by\n  have secret : True := by sorry\n  sorry\n" + code
        after = assess({"Readings.lean": edited}, baseline=r)
        self.assertEqual([f["rule"] for f in hints(r)], ["CON001", "CON001", "CON005"])
        self.assertEqual(
            [(f["fingerprint"], f["line"] + 2) for f in hints(r)],
            [(f["fingerprint"], f["line"]) for f in hints(after)],
        )
        self.assertEqual(r["score"], after["score"])
        self.assertTrue(all(f["state"] == "retained" for f in hints(after)))
        self.assertNotIn("secret", json.dumps(after))

    def test_skip_observable_tests_and_missing_values(self):
        text = """def missing (b : Bool) : Nat := if b then sorry else sorry
def infer (b : Bool) : Nat := if b then _ else _
def outer : Nat := id sorry
def useHead (xs : List Bool) : Nat := if xs.head! then 3 else 3
def index (xs : Array Bool) : Nat := if xs[0]! then 3 else 3
def tracing (b : Bool) : Nat := if (dbg_trace "checking"; b) then 3 else 3
def useful (b : Bool) : Nat := if b then 41 else 41 + 1
"""
        r = source(text)
        self.assertFalse(hints(r))
        rules = [d["rule"] for d in r["findings"]]
        self.assertEqual(rules.count("COR001"), 3)
        self.assertEqual(rules.count("COR003"), 2)
        self.assertIn("CLR007", rules)

    def test_selected_imports_shadow_underlying_constants(self):
        definitions = """namespace Campus
def true : Nat := 11
def false : Nat := 27
def id (x : Nat) := x + 5
end Campus
"""
        calls = """import Rates
namespace Campus
def rate (b : Bool) : Nat := if b then true else false
def num (n : Nat) : Nat := id n
def raw (n : Nat) : Nat := _root_.id n
end Campus
"""
        r = assess({"Rates.lean": definitions, "Jobs.lean": calls})
        self.assertEqual(
            [(f["rule"], f["declaration"]) for f in hints(r)], [("CON006", "Campus.raw")]
        )
