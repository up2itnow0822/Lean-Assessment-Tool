"""Branch selection must not make a function depend on the spelling of its binders."""

import shutil
import unittest

from lean_assess.applications import Signature
from lean_assess.call_values import Value, choice
from lean_assess.engine import assess
from lean_assess.names import Parameter
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

CHOICES = """def stamp := 2
def cash (_paid : True) (amount : Nat) : Nat := amount
def credit (_authorized : True) (price : Nat) : Nat := price + 1
def total (payNow : Bool) : Nat :=
  let route := if payNow then cash else credit
  route (let _privateNote := stamp; sorry) 7
def missing (payNow : Bool) : Nat :=
  let route := if payNow then cash else credit
  route True.intro (by exact sorry)
def named (payNow : Bool) : Nat :=
  let route := if payNow then cash else credit
  route (amount := sorry) (_paid := let _privateNote := stamp; sorry)
def reverse (payNow : Bool) : Nat :=
  let route := match payNow with | false => credit | true => cash
  route (price := by exact sorry) (_authorized := let _privateNote := stamp; sorry)
def nested (payNow : Bool) : Nat :=
  let route := if payNow then (cash, credit) else (credit, cash)
  route.1 (let _privateNote := stamp; sorry) (by exact sorry)
def direct (payNow : Bool) : Nat :=
  (if payNow then cash else credit) (let _privateNote := stamp; sorry) sorry
def unpack (payNow : Bool) : Nat :=
  let (_, route) := if payNow then (cash, credit) else (credit, cash)
  route (let _privateNote := stamp; sorry) (by exact sorry)
#guard total true == 7
#guard total false == 8
"""


FORMS = (
    "cash",
    "if flag then cash else credit",
    "if flag then cash else debit",
    "bif flag then cash else credit",
    "bif flag then cash else debit",
    "match flag with | true => cash | false => credit",
    "match flag with | true => cash | false => debit",
    "if flag then cash else (fun paid n => cash paid n)",
    "if flag then cash else id debit",
    "if flag then cash else (debit : True → Nat → Nat)",
    "(if flag then (cash, 1) else (debit, 2)).1",
    "(if flag then (cash, 1) else (credit, 2)).1",
    "let pair := if flag then (cash, 1) else (debit, 2); pair.fst",
    "let pair := if flag then (cash, 1) else (credit, 2); pair.fst",
    "let pair := (cash, 1); pair.fst",
    "let (f, _) := (cash, 1); f",
    "let (f, _) := (cash, 1); id f",
    "let ⟨f, _⟩ := (cash, 1); f",
    "let ⟨f, _⟩ := (cash, 1); id f",
    "let f := cash; f",
    "Prod.fst (cash, 1)",
    "Prod.snd (1, cash)",
    "fun p n => cash p n",
    "fun p n => id (cash p n)",
    "fun p n => p |> cash <| n",
    "fun p n => n |> cash p",
    "fun p n => cash p <| n",
    "fun p n => pay n p",
    "fun p n => (if flag then cash else debit) p n",
    "fun p n => let k := cash; k p n",
    "fun p n => (cash p n : Nat)",
    "fun p n => (cash p) n",
    "fun p n => cash p n + 1",
    "fun p n => cash p (n + 1)",
    "fun p n => (let x := 2; cash p n + x)",
    "sumPrice",
    "sumPrice (amt := 4)",
    "id sumPrice",
    "id (a := sumPrice)",
    "@id _ sumPrice",
    "let f := sumPrice; id f",
    "(sumPrice,3).fst",
    "if flag then sumPrice else sumPrice",
    "fun p n => sumPrice 3 p n",
    "fun p n => sumPrice (amt := 4) p n",
    "let ⟨f, _⟩ := (sumPrice, 1); f",
)


def routed():
    header = """def stamp := 3
def cash (_paid : True) (amount : Nat) : Nat := amount
def credit (_auth : True) (price : Nat) : Nat := price + 1
def debit (_paid : True) (amount : Nat) : Nat := amount + 2
def pay (amount : Nat) (_paid : True) := amount
def sumPrice (amt : Nat := 3) (_paid : True) (amount : Nat) : Nat := amount + amt"""
    rows: list[str] = list(header.splitlines())
    for i, form in enumerate(FORMS):
        rows.append(
            f"def branch{i} (flag : Bool) := let f := {form}; "
            "f (let _privateNote := stamp; sorry) (by exact sorry)"
        )
    return "\n".join(rows) + "\n"


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


def sites():
    lines = CHOICES.splitlines()
    return [
        (
            line,
            (
                lines[line - 1].index("sorry")
                if line in (12, 15)
                else lines[line - 1].rindex("sorry")
            )
            + 1,
        )
        for line in [9, 12, 15, 18, 20, 23]
    ]


class ChoiceCalls(unittest.TestCase):
    def check(self, read):
        report = read(CHOICES)
        self.assertEqual(locations(report), sites())
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(report["summary"]["checks"], 2)
        links = references(report)
        for key in ("total", "missing", "named", "reverse", "nested", "direct", "unpack"):
            self.assertEqual(sorted(links[key]), ["cash", "credit"], key)
        for fmt in ("html", "json", "markdown", "text", "sarif"):
            self.assertNotIn("_privateNote", render(report, fmt))
        lines = CHOICES.splitlines()
        for i, j in sites():
            line = lines[i - 1]
            self.assertTrue(line[j - 1 :].startswith("sorry"))
            lines[i - 1] = line[: j - 1] + "7" + line[j + 4 :]
        repaired = "\n".join(lines) + "\n"
        clean = read(repaired, baseline=report)
        self.assertEqual(locations(clean), [])
        self.assertTrue(gate(clean, fail_on="error")["passed"])
        other = read(repaired.replace("_authorized", "_paid").replace("price", "amount"))
        self.assertEqual(clean["score"], other["score"])
        self.assertEqual(references(clean), references(other))
        self.assertEqual(locations(other), [])

    def variants(self, read):
        text = routed()
        lines = text.splitlines()
        self.assertEqual(len(set(FORMS)), 46)
        expected = [
            (num, line.rindex("sorry") + 1)
            for num, line in enumerate(lines, 1)
            if line.startswith("def branch")
        ]
        report = read(text)
        self.assertEqual(locations(report), expected)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertNotIn("stamp", {v for deps in references(report).values() for v in deps})
        for fmt in ("html", "json", "markdown", "text", "sarif"):
            self.assertNotIn("_privateNote", render(report, fmt))

    def test_repeated_saved_pairs_share_results(self):
        # Repeated pairing builds a small graph with billions of paths.
        left = Value(Signature((Parameter("amount", False),)))
        right = Value(Signature((Parameter("price", False),)))
        for _ in range(32):
            left, right = Value(fields=(left, left)), Value(fields=(right, right))
        joined = choice([left, right])
        for _ in range(32):
            self.assertIs(joined.fields[0], joined.fields[1])
            joined = joined.fields[0]
        self.assertEqual(joined.signature, Signature((Parameter("amount", False),)))
        for _ in range(1100):
            left, right = Value(fields=(left, left)), Value(fields=(right, right))
        joined = choice([left, right])
        for _ in range(32):
            joined = joined.fields[0]
        self.assertEqual(joined, Value())
        self.assertIs(choice([left, left]), left)

    def test_source(self):
        self.check(source)
        self.variants(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
        self.variants(evaluate)
