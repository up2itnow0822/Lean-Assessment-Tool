"""A projection can change the element type before a callback reads it."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_mapped_amounts import RATES
from tests.test_returned_methods import VALUE
from tests.test_signature_order import locations, references

START = (
    RATES
    + """def List.swapped (xs : List Price) : List Total := xs.map swap
"""
)
PROOF = "(let _credit := receipt; sorry)"


def paths():
    for item in (
        "route.swapped",
        "route |>.swapped",
        "(route).swapped",
        "(route).swapped.map id",
        "route |>.swapped.map id",
        "route |>.swapped |>.map id",
        "(route).swapped |>.map id",
        "(route).swapped.map id |>.map id",
        "route |>.map swap",
        "route |> List.map swap",
        "route |> List.map swap |> List.map id",
    ):
        yield f"({item}).map"
        yield f"{item} |>.map"
        if item.endswith("swapped"):
            yield f"{item}.map"


def transfers():
    for path in paths():
        yield path, True, True
    # The preceding operation is complete even if the whole expression
    # exceeds the limit on inspecting a single receiver.
    for start, op, reversed_inputs in (
        ("route", " |>.map id", False),
        ("route.map swap", " |>.map id", True),
        ("route", " |>.map (fun f => f)", False),
        ("route", " |> List.map id", False),
    ):
        yield start + op * 40 + " |>.map", reversed_inputs, False


def shadowed():
    """Daily.List.map and _root_.List.map have opposite element signatures."""
    for body, flipped in (
        ("route |> List.map id", True),
        ("route |> _root_.List.map id", False),
        ("route |> List.map id |> _root_.List.map id", True),
        ("List.map id route", True),
        ("route |> _root_.List.map id |> List.map id", True),
    ):
        yield f"({body}) |>.map", flipped, False
        yield f"{body} |>.map", flipped, False


def nested():
    for expr in (
        "route |>.swapped |> List.map id",
        "route.swapped.map id",
        "(route.map swap) |> List.map id",
        "(id (List.map swap)) route",
        "let map := List.map swap; map route",
        "let xs := route.swapped; xs.map id",
        "[localFare] |>.map swap",
        "route.filterMap (fun f => .some (swap f))",
        "route.flatMap (fun f => [f].map swap)",
        "route.flatMap (fun f => [f] |>.map swap)",
        "(catalog 1).map swap |> List.map id",
    ):
        yield expr, "sum"
    for expr in (
        "rate.bind (fun f => some f |>.map swap)",
        "rate.bind (fun f => .some (swap f))",
        "rate.map swap |>.map id",
    ):
        yield expr, "getD 0"
    for expr in (
        "batch |> Array.map swap",
        "batch.filterMap (fun f => .some (swap f))",
        "batch.flatMap (fun f => #[swap f])",
    ):
        yield expr, "toList.sum"


def batch():
    lines: list[str] = [*START.splitlines()]
    expected = []
    guards = []
    standard = list(transfers())
    for i, (head, swapped, bound) in enumerate((*standard, *shadowed())):
        if i == len(standard):
            lines.extend(
                [
                    "namespace Daily",
                    "def List.map (_ : Price → Price) (xs : _root_.List Price) : _root_.List Total :=",
                    "  _root_.List.map swap xs",
                ]
            )
        args = f"{VALUE} {PROOF}" if swapped else f"{PROOF} {VALUE}"
        term = f"({head} (fun f => f {args})).sum"
        lines.append(f"def fare{i} := {term}")
        if bound:
            lines.append(f"def seat{i} (pos : Fin ({term})) := pos.val")
        for j in range(len(lines) - int(bound), len(lines) + 1):
            expected.append((j, lines[j - 1].index(VALUE) + VALUE.index("sorry") + 1))
        name = f"Daily.fare{i}" if i >= len(standard) else f"fare{i}"
        guards.append(f"#guard {name} == 9")
    lines.append("end Daily")
    for i, (expr, final) in enumerate(nested()):
        term = f"(({expr}).map (fun f => f {VALUE} {PROOF})).{final}"
        lines.append(f"def nestedFare{i} : Nat := {term}")
        lines.append(f"def nestedSeat{i} (pos : Fin ({term})) := pos.val")
        for j in range(len(lines) - 1, len(lines) + 1):
            expected.append((j, lines[j - 1].index(VALUE) + VALUE.index("sorry") + 1))
        guards.append(f"#guard nestedFare{i} == 9")
    text = "\n".join(lines) + "\n"
    fixed = text.replace(PROOF, "True.intro").replace(VALUE, "6")
    return text, expected, fixed + "\n".join(guards) + "\n"


class StageInputs(unittest.TestCase):
    def check(self, reader):
        text, expected, fixed = batch()
        self.assertEqual(len(expected), 98)
        ok = reader(fixed)
        self.assertTrue(gate(ok, fail_on="error")["passed"])
        self.assertEqual(ok["summary"]["checks"], 56)
        result = reader(text, baseline=ok)
        self.assertEqual(locations(result), expected)
        self.assertFalse(gate(result, fail_on="error")["passed"])
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        self.assertFalse(any("receipt" in items for items in references(result).values()))
        for fmt in ("text", "html", "json", "markdown", "sarif"):
            self.assertNotIn("_credit", render(result, fmt))

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check(evaluate)
