"""A witness tactic and a quantified type own different commas."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

START = """abbrev Claim := True
abbrev Amount := Nat
def rate := 5
namespace Pricing
abbrev Claim := Nat
abbrev Amount := True
def rate := 2
end Pricing
"""
FIRST = (
    "have _ok : ∃ i : Nat, i = 3 := by exists 3",
    "have _ok : ∃ i : Nat, i = 3 := by exact ⟨3, rfl⟩",
    "have _ok : ∃ i : Nat, i = 3 := by { exists 3 }",
    "let _ok : ∃ i : Nat, i = 3 := by exists 3",
    "let _ok : ∃ i : Nat, i = 3 := ⟨3, rfl⟩;",
    "let _ok : ∃ i : Nat, i = 3 := (by exact ⟨3, rfl⟩)",
    "have _ok : exists i : Nat, i = 3 := by exists 3",
    "have _ok : ∃ i j : Nat, i + j = 5 := by exists 3, Pricing.rate",
    "have _ok : ∃ i : Nat, i = 2 := by exists Pricing.rate",
    "have _ok : ∃ i : Nat, i = 3 := by\n      exists 3",
    "have _ok : ∃ i : Nat, i = 3 := by\n      skip\n      exists 3",
    "have _ok : ∃ i : Nat, i = 3 := by first | exists 3 | exact ⟨3, rfl⟩",
    *(
        f"have _ok : ∃ i : Nat, i = 3 := by\n      {prefix} exists 3"
        for prefix in (
            "repeat",
            "repeat'",
            "repeat1'",
            "iterate",
            "iterate 1",
            "try repeat",
            "focus",
            "all_goals",
            "any_goals",
            "with_reducible",
            "with_reducible_and_instances",
            "with_unfolding_all",
            "with_unfolding_none",
            "show_term",
            "classical",
        )
    ),
)
OTHER = (
    "let _p : Claim := sorry; rate",
    "let _p := show Claim from sorry; rate",
    "have _p : Claim := sorry; rate",
    "let _p := (sorry : Claim); rate",
    "let _v : Amount := sorry; rate",
)


def pairs():
    text, holes = START, []
    for i, first in enumerate(FIRST):
        for j, second in enumerate(OTHER):
            name = f"cost{i}_{j}"
            text += f"def {name} : Nat × Nat :=\n  (open Pricing in\n    {first}\n    3,\n"
            line = f"    ({second}))"
            if "Amount" in second:
                holes.append((name, text.count("\n") + 1, line.index("sorry") + 1))
            text += line + f"\n#guard {name} == (3, 5)\n"
    return text, holes


class WitnessCommas(unittest.TestCase):
    def verify(self, reader):
        source, expected = pairs()
        r = reader(source)
        errors = [e for e in r["findings"] if e["severity"] == "error"]
        self.assertTrue(all(e["rule"] == "COR001" for e in errors), errors[:3])
        self.assertEqual([(e["declaration"], e["line"], e["column"]) for e in errors], expected)
        total = len(FIRST) * len(OTHER)
        self.assertEqual(r["summary"]["checks"], total)
        self.assertFalse(r["summary"].get("unconfirmed_checks"))
        self.assertFalse(r["summary"]["uncertain_regions"])
        costs = [u for u in r["files"][0]["declarations"] if u["name"].startswith("cost")]
        self.assertEqual(len(costs), total)
        for row in costs:
            first = row["line"] + 2
            last = row["end_line"] - 2
            first_text = source.splitlines()[first - 1]
            last_text = source.splitlines()[last - 1]
            with self.subTest(unit=row["name"]):
                self.assertIn(
                    [first, first_text.index(first_text.strip()) + 1, last, len(last_text) + 1],
                    r["files"][0]["embedded_ranges"],
                )
        for unit in costs:
            self.assertIn("rate", unit["references"], unit["name"])
            self.assertNotIn("Pricing.rate", unit["references"], unit["name"])

    def test_source(self):
        self.verify(lambda text: assess({"Pairs.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.verify(evaluate)


CONTINUATIONS = """def fee := 7
def credit : Nat :=
  have _ok : 2 ≤ 3 := Nat.le_succ ..
  fee + (sorry : Nat)
def nextValue : Nat := by
  have _ok : 2 = 2 := by conv =>
    lhs
    rfl
  exact fee + (sorry : Nat)
def amount : Nat := Id.run do
  let value ← pure (sorry : Nat)
  if h : value = 2 then return fee
  let mut sum := value
  sum := sum + fee
  return sum
def another : Nat := Id.run do
  let value : Nat <- pure (sorry : Nat)
  if h : value = 2 then return fee
  let mut sum := value
  sum := sum + fee
  return sum
def total : Nat :=
  have _ok : 2 ≤ 3 := Nat.le_succ ..
  fee + 1
#guard total == 8
"""


class ProofContinuations(unittest.TestCase):
    def check(self, reader):
        r = reader(CONTINUATIONS)
        rows = r["files"][0]
        self.assertEqual(r["summary"]["checks"], 1)
        self.assertFalse(r["summary"].get("unconfirmed_checks"))
        self.assertEqual(
            [
                (f["line"], f["column"], f["rule"])
                for f in r["findings"]
                if f["severity"] == "error"
            ],
            [
                (line, raw.index("sorry") + 1, "COR001")
                for line, raw in enumerate(CONTINUATIONS.splitlines(), 1)
                if "sorry" in raw
            ],
        )
        names = {u["name"] for u in rows["declarations"] if u["references"] == ["fee"]}
        self.assertEqual(names, {"credit", "nextValue", "amount", "another", "total"})
        self.assertIn([6, 3, 8, 8], rows["embedded_ranges"])

    def test_source(self):
        self.check(lambda text: assess({"Fares.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.check(evaluate)


SYMBOLS = ("∃+", "∀+", "+∃", "+∀", "exists+", "forall+")


def joined():
    operators = "".join(f'scoped infix:65 " {op} " => Nat.add\n' for op in SYMBOLS)
    text = START.replace("end Pricing", operators + "end Pricing")
    holes = []
    for i, symbol in enumerate((*SYMBOLS, "+")):
        for j, second in enumerate(OTHER):
            name = f"sum{i}_{j}"
            text += f"def {name} : Nat × Nat :=\n  (open Pricing in\n    1 {symbol} 2,\n"
            line = f"    ({second}))"
            if "Amount" in second:
                holes.append((name, text.count("\n") + 1, line.index("sorry") + 1))
            text += line + f"\n#guard {name} == (3, 5)\n"
    return text, holes


class OperatorCommas(unittest.TestCase):
    def verify(self, read):
        text, expected = joined()
        r = read(text)
        errors = [
            (d["declaration"], d["line"], d["column"])
            for d in r["findings"]
            if d["severity"] == "error"
        ]
        self.assertEqual(errors, expected)
        units = [d for d in r["files"][0]["declarations"] if d["name"].startswith("sum")]
        self.assertEqual(len(units), 35)
        self.assertEqual(r["summary"]["checks"], 35)
        self.assertTrue(
            all("rate" in d["references"] and "Pricing.rate" not in d["references"] for d in units)
        )

    def test_source(self):
        self.verify(lambda src: assess({"Operators.lean": src}))

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_trusted(self):
        self.verify(evaluate)
