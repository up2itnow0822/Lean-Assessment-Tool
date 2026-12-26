"""Keep shadowed receivers and proof arguments out of the wrong cohesion group."""

import shutil
import unittest
from itertools import product

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

METHODS = (
    "def List.days (ys : List Nat) (_paid : True) (n : Nat) : Nat := n + ys.length",
    "def Array.days (ys : Array Nat) (n : Nat) (_paid : True) : Nat := n + ys.size + 2",
    "def referenceId := 36",
)


def tools():
    for expr in (
        "(id ys).days",
        "(id (id ys)).days",
        "(@id _ ys).days",
        "(id (α := List Nat) ys).days",
        "id ys |>.days",
        "(show List Nat by exact ys).days",
        "((fun k => k) ys).days",
        "(let zs := ys; zs).days",
    ):
        yield f"let ys : List Nat := [7]; {expr} X"
    yield "let (ys, _) := ([7], 5); (ys).days X"
    yield "(fun ys => ys.days X) ([7] : List Nat)"


def delivery():
    rows: list[str] = list(METHODS)
    expected = []
    for form, bound in product(tools(), (True, False)):
        expr = form.replace("X", "(let _receipt := referenceId; sorry) sorry")
        rhs = f"(i : Fin ({expr})) := i.val" if bound else f": Nat := {expr}"
        rows.append(f"def route{len(rows)} (ys : Array Nat) {rhs}")
        expected.append((len(rows), rows[-1].rindex("sorry") + 1))
        rows.append(f"#guard ({form.replace('X', 'True.intro 3')}) == 4")
    return "\n".join(rows) + "\n", expected


def connection(outer):
    # With nine other references, a second dependency crosses the default limit.
    rows: list[str] = list(METHODS)
    terms = [f"step{i}" for i in range(1, 10)]
    rows.extend(f"def {name} : Nat := {i}" for i, name in enumerate(terms, 1))
    bound = "let ys : List Nat := [9]; (id ys).days True.intro 3"
    rows.append(f"def total (ys : Array Nat) (i : Fin ({bound})) : Nat :=")
    base = "ys.days 3 True.intro" if outer else "List.days [4] True.intro 3"
    rows.append("  " + " + ".join([base, "i.val", *terms]))
    rows.append(f"#guard total #[2] ⟨1, by decide⟩ == {52 if outer else 50}")
    return "\n".join(rows) + "\n"


class ReceiverBindings(unittest.TestCase):
    def check_reader(self, reader):
        text, expected = delivery()
        report = reader(text)
        self.assertEqual(len(expected), 20)
        self.assertEqual(report["summary"]["checks"], 20)
        self.assertEqual(locations(report), expected)
        self.assertNotIn("_receipt", render(report, "json"))
        routes = [refs for k, refs in references(report).items() if k.startswith("route")]
        self.assertEqual(routes, [["List.days"]] * 20)
        for outer in (True, False):
            summary = reader(connection(outer))
            self.assertEqual(summary["summary"]["checks"], 1)
            self.assertFalse(locations(summary))
            names = references(summary)["total"]
            self.assertEqual(len(names), 10 + int(outer))
            self.assertIn("List.days", names)
            self.assertEqual("Array.days" in names, outer)
            self.assertEqual(gate(summary, thresholds={"cohesion": 100})["passed"], not outer)

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)
