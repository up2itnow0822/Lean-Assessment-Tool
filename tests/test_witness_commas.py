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
