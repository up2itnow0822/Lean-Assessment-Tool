"""A forward pipe precedes the last input of a reverse pipe."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

PIPES = """def secretCode : Nat := 4
def post (base : Nat) (_ok : True) (amount : Nat) : Nat := base + amount
def add (base amount : Nat) (_ok : True) := base + amount
def first := True.intro |> post 2 <| sorry
def second := let bill := post 2; True.intro |> bill $ (by exact sorry)
def third := ((let _internalReview := secretCode; sorry) |> post 2) (by exact sorry)
def fourth := (let _internalReview := secretCode; sorry) |> post (base := 2) <| 7
def fifth := let bill := add 2; 7 |> bill <| (by let _internalReview := secretCode; exact sorry)
def sixth := (by exact sorry) |> add 2 <| (let _internalReview := secretCode; sorry)
def seventh := let bill := post 2; (let _internalReview := secretCode; sorry) |> bill <| 7
def eighth := 7 |> add 2 $ (let _internalReview := secretCode; sorry)
def ninth := let bill := add 2; sorry |> bill <| True.intro
def tenth := let bill := post 2; (True.intro |> bill) sorry
def ready (n : Nat) (_h : n ≤ (True.intro |> post 2 <| sorry)) := n
def sent (n : Nat) (_h : n < (7 |> add 2 <| (let _internalReview := secretCode; sorry))) := n
#guard fourth == 9
#guard fifth == 9
#guard seventh == 9
#guard eighth == 9
"""


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


def expected(text, lines):
    return [
        (no, line.index("sorry") + 1) for no, line in enumerate(text.splitlines(), 1) if no in lines
    ]


class MixedPipes(unittest.TestCase):
    def check(self, read):
        report = read(PIPES)
        errors = expected(PIPES, [4, 5, 9, 12, 13, 14])
        errors.append((6, PIPES.splitlines()[5].rindex("sorry") + 1))
        self.assertEqual(locations(report), sorted(errors))
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(report["summary"]["checks"], 4)
        self.assertFalse(gate(report, fail_on="error")["passed"])
        self.assertFalse(any("secretCode" in links for links in references(report).values()))
        for fmt in ("json", "html", "sarif", "text", "markdown"):
            self.assertNotIn("_internalReview", render(report, fmt))

    def test_source(self):
        self.check(source)

    def test_lambda_binders_in_a_type_are_not_arguments(self):
        code = "def empty (q : Prop) (_a : PSigma fun (_ : q) => Nat) := 0"
        self.assertEqual(source(code)["files"][0]["embedded_ranges"], [])

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
