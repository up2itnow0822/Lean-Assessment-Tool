"""Program-only branch and spacing advice, including compiler-checked counterexamples."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.render import render

from .test_assertions import evaluate

IDS = ("CON007", "CON008", "FMT006", "FMT007")

PROGRAM = """def mayOpen (blocked : Bool) : Bool :=
  if blocked then false else true

def accepted (n : Nat) : Bool :=
  if n < 5 then Bool.false else _root_.Bool.true

def ready (n : Nat) (closed : Bool) : Bool :=
  if n == 0 then false else (bif closed then false else true)

def elapsed (seconds : Nat) : Nat :=
  if seconds == 0 then seconds / 60 else seconds / 60

def scaled (k : Nat) (p : Bool) : Nat :=
  let result := if p then k * 3 else k * 3; result

def stride (n : Nat) : Nat :=
            n + 2





private def stop : Nat := 0

theorem skipped (p : Bool) : True := by
  have : Bool := if p then false else true
  trivial

#guard mayOpen false
#guard !mayOpen true
#guard accepted 5
#guard !accepted 4
#guard ready 4 false
#guard elapsed 127 == 2
#guard scaled 5 false == 15
#guard stride 3 == 5
#guard stop == 0
"""

COUNTEREXAMPLES = """def custom (true false : Nat) (b : Bool) : Nat :=
  if b then false else true
def named (b : Bool) : Nat :=
  let false := 3
  let true := 4
  if b then false else true
def longer (n : Nat) (b : Bool) : Nat :=
  if b then n / 3 else n / 3 + 1
def switched (n : Nat) (b : Bool) : Nat :=
  if b then n - 3 else 3 - n
def shadow (o : Option Nat) (n : Nat) : Nat :=
  if let some n := o then n * 3 else n * 3
def witness (n : Nat) : Nat :=
  if _h : n > 0 then n / 3 else n / 3
def count : StateM Nat Bool := do
  pure (if (← modifyGet fun n => (n == 0, n + 1)) then false else true)
def partialTest (items : List Bool) (n : Nat) : Nat :=
  if items.head! then n ^ 2 else n ^ 2
def traced (b : Bool) (n : Nat) : Nat :=
  if (dbg_trace "observed"; b) then n % 2 else n % 2
def retry (b : Bool) : Bool :=
  if b then false else true && b
def similar (n : Nat) (b : Bool) : Nat :=
  if b then n / 30 else n / 3

#guard custom 7 22 true == 22
#guard named true == 3
#guard longer 6 false == 3
#guard switched 6 true == 3
#guard shadow (some 4) 0 == 12
#guard shadow none 2 == 6
#guard (count.run 2).2 == 3
"""


def selected(report):
    return [d for d in report["findings"] if d["rule"] in IDS]


def scan(text, **kw):
    return assess({"Readings.lean": text}, **kw)


def repair():
    return (
        PROGRAM.replace("if blocked then false else true", "!blocked")
        .replace("if n < 5 then Bool.false else _root_.Bool.true", "!(decide (n < 5))")
        .replace("(bif closed then false else true)", "!closed")
        .replace("if seconds == 0 then seconds / 60 else seconds / 60", "seconds / 60")
        .replace("if p then k * 3 else k * 3", "k * 3")
        .replace("            n + 2", "  n + 2")
        .replace("\n" * 6, "\n\n")
    )


class ProgramAdvice(unittest.TestCase):
    def expect_targets(self, report):
        self.assertFalse([f["rule"] for f in report["findings"] if f["severity"] == "error"])
        self.assertEqual(report["summary"]["checks"], 9)
        self.assertEqual(report["summary"]["proofs_excluded"], 1)
        actual = [(d["rule"], d["line"], d["column"]) for d in selected(report)]
        self.assertEqual(
            actual,
            [
                ("CON007", 2, 3),
                ("CON007", 5, 3),
                ("CON007", 8, 30),
                ("CON008", 11, 3),
                ("CON008", 14, 17),
                ("FMT006", 17, 13),
                ("FMT007", 23, 9),
            ],
        )
        self.assertNotIn("move_key", selected(report)[-1])

    def no_advice(self, report):
        self.assertFalse([f["rule"] for f in report["findings"] if f["severity"] == "error"])
        self.assertEqual(selected(report), [])

    def test_lf_crlf_and_repairs(self):
        for sep in ("\n", "\r\n"):
            with self.subTest(sep=sep):
                self.expect_targets(scan(PROGRAM.replace("\n", sep)))
        current = scan(repair(), baseline=scan(PROGRAM))
        self.no_advice(current)
        self.assertEqual(len(selected({"findings": current["comparison"]["resolved_findings"]})), 7)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean_checks_the_outputs(self):
        self.no_advice(evaluate(COUNTEREXAMPLES))
        self.no_advice(evaluate(repair()))
        self.expect_targets(evaluate(PROGRAM))

    def test_actions_and_longer_expressions(self):
        self.no_advice(scan(COUNTEREXAMPLES))

    def test_suggestions_never_cross_proof_gaps(self):
        for proof in ["trivial", "(by trivial)"]:
            text = f"""def takeOne (_h : True) : Nat := 1
def balance (x : Nat) (p : Bool) : Nat :=
  if p then takeOne {proof} + x else takeOne {proof} + x
"""
            self.assertEqual(selected(scan(text)), [])

    def test_proofs_literals_and_comments_keep_spacing_private(self):
        text = """def first : Nat := 1





theorem evidence : True :=
            trivial





def second : Nat :=
  -- This comment is part of the code explanation.
            2





-- The next definition starts a new group.
def third : Nat := 3

def fourth : String := "begin





            end"
"""
        self.no_advice(scan(text))

    def test_optional_and_exported(self):
        result = scan(PROGRAM)
        self.assertEqual(len(selected(result)), 7)
        self.assertEqual(selected(scan(PROGRAM, policy=Policy(ignore=IDS))), [])
        for kind in ("text", "markdown", "html", "sarif", "json"):
            exported = render(result, kind)
            for code in IDS:
                self.assertIn(code, exported)
        rows = json.loads(render(result, "sarif"))["runs"][0]["results"]
        self.assertEqual(
            [r["ruleId"] for r in rows if r["ruleId"] in IDS], [r["rule"] for r in selected(result)]
        )

    def test_large_gaps_and_indents(self):
        for width in range(8):
            text = "def first : Nat := 0\n" + "\n" * width + "abbrev last : Nat := 1\n"
            self.assertEqual(
                [t["rule"] for t in selected(scan(text))], ["FMT007"] if width >= 4 else []
            )
        for indent in [1, 2, 3, 4, 6, 7, 8, 12, 16]:
            text = "private def measure : Nat :=\n" + " " * indent + "72\n"
            self.assertEqual(
                [t["rule"] for t in selected(scan(text))], ["FMT006"] if indent >= 8 else []
            )
