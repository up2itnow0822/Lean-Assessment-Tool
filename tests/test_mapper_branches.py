"""Empty branches do not change a function. Project mappers can change it."""

import shutil
import unittest

from lean_assess.render import render
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

START = """abbrev Price := True → Nat → Nat
abbrev Total := Nat → True → Nat
def rate : Price := fun _ x => x+3
def routes : List Price := [rate]
def possible : Option Price := some rate
def marker := 3
def swap : Price → Total := fun r x h => r h x
"""

PROJECT = """namespace Trip
def some (r : Price) : Option Total := Option.some (swap r)
def pure (r : Price) : Option Total := Option.some (swap r)
def select (r : Price) : Option Total := if true then Option.some (swap r) else none
def choose (r : Price) : List Total := [swap r]
"""

SAME = (
    "routes.filterMap (fun r => .some r)",
    "routes.filterMap (fun r => if true then some r else none)",
    "routes.filterMap (fun r => if false then .none else .some r)",
    "routes.filterMap (fun r => match true with | true => some r | false => none)",
    "routes.filterMap (fun r => id (some r))",
    "routes.filterMap (fun r => pure r)",
    "routes.filterMap (fun r => Option.guard (fun _ => true) r)",
    "routes.flatMap (fun r => if true then [r] else [])",
    "routes.flatMap (fun r => id [r])",
    "routes.map (fun r => (fun (t : Price) => t) r)",
    "routes.map (fun r => match true with | true => r | false => rate)",
    "routes.map (fun r => let f := id; f r)",
)

REVERSE = (
    "routes.map (fun r => (id swap) r)",
    "routes.filterMap (fun r => if true then some (swap r) else none)",
    "routes.flatMap (fun r => if false then [] else [swap r])",
    "routes.flatMap (fun r => match false with | true => [] | false => [swap r])",
)


def examples():
    for expr in SAME:
        yield expr, False
    for expr in REVERSE:
        yield expr, True
    yield "", False
    yield "routes.filterMap some", True
    yield "routes.filterMap (fun r => some r)", True
    yield "possible.bind (fun r => pure r)", True
    yield "routes.filterMap select", True
    yield "routes.filterMap (fun r => select r)", True
    yield "routes.flatMap choose", True
    yield "routes.filterMap (fun r => .some r)", False
    yield "routes.filterMap _root_.Option.some", False
    yield "routes.filterMap (fun r => let some := select; some r)", True


def study():
    lines: list[str] = [*START.splitlines()]
    holes = []
    proof = "(let _stamp := marker; sorry)"
    amount = "(by exact sorry)"
    for expr, changed in examples():
        if not expr:
            lines.extend(PROJECT.splitlines())
            continue
        args = f"{amount} {proof}" if changed else f"{proof} {amount}"
        finish = "getD 0" if expr.startswith("possible") else "sum"
        value = f"(({expr}).map (fun f => f {args})).{finish}"
        lines.append(f"def quote{len(lines)} : Nat := {value}")
        holes.append((len(lines), lines[-1].index(amount) + 11))
        lines.append(f"def seat{len(lines)} (i : Fin ({value})) := i.val")
        holes.append((len(lines), lines[-1].index(amount) + 11))
    return "\n".join([*lines, "end Trip", ""]), holes


class MapperBranches(unittest.TestCase):
    def check_reader(self, reader):
        program, expected = study()
        report = reader(program)
        self.assertEqual(len(expected), 50)
        self.assertEqual(locations(report), expected)
        self.assertFalse(any("marker" in uses for uses in references(report).values()))
        for fmt in ("json", "html", "sarif", "markdown", "text"):
            self.assertNotIn("_stamp", render(report, fmt))

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)
