"""A function and the value it returns can have different methods with the same name."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

DISTANCES = """abbrev Meter := Nat → Nat
def Meter.days (_ : Meter) (_paid : True) (n : Nat) : Nat := n + 30
def Nat.days (x : Nat) (n : Nat) (_paid : True) : Nat := n + x
def makeMeter (inc : Nat) : Meter := fun x => x + inc
def adjust : Nat → Meter := fun inc x => x + inc
def twice (f : Meter) : Meter := fun x => f (f x)
abbrev Maker := Nat → Meter
def build : Maker := fun inc x => x + inc
def receipt := 3
"""

SAVED = (
    "m",
    "(m)",
    "id m",
    "if true then m else m",
    "makeMeter 3",
    "adjust 3",
    "twice m",
    "build 3",
    "id (build 3)",
    "(fun (f : Meter) => f) m",
    "(let f := m; f)",
    "(m : Meter)",
    "show Meter from m",
    "(id m : Meter)",
)

STAGES = (
    "makeMeter 3",
    "adjust 3",
    "twice (makeMeter 1)",
    "build 3",
    "step 3",
    "make 3",
)


def uses():
    for rhs in SAVED:
        yield f"let saved := {rhs}; ", "id saved", "saved 3"
    for lhs in STAGES:
        yield "", f"id ({lhs})", f"id ({lhs} 3)"
    for expr in ("id m 5", "5 |> m", "m <| 5", "@m 5", "m (5 + 3)", "m 5 + 3"):
        yield "", "id m", f"id ({expr})"


def calls():
    rows: list[str] = [*DISTANCES.splitlines()]
    sites = []
    methods = {}
    proof = "(let _paidInvoice := receipt; sorry)"
    hole = "(by exact sorry)"
    for i, (binding, value, number) in enumerate(uses()):
        header = "(m : Meter)"
        if "step " in value:
            header = "(step : Nat → Meter)"
        if "make " in value:
            header = "(make : Maker)"
        for kind, term, args in (
            ("Meter", value, f"{proof} {hole}"),
            ("Nat", number, f"{hole} {proof}"),
        ):
            name = f"from{kind}{i}"
            body = f"{binding}({term}).days {args}"
            rhs = f"(i : Fin ({body})) := i.val" if i % 2 else f": Nat := {body}"
            rows.append(f"def {name} {header} {rhs}")
            sites.append((len(rows), rows[-1].index(hole) + 11))
            methods[name] = kind + ".days"
    return "\n".join(rows) + "\n", sites, methods


class MethodResults(unittest.TestCase):
    def check_reader(self, reader):
        text, sites, methods = calls()
        report = reader(text)
        self.assertEqual(len(sites), 52)
        self.assertEqual(locations(report), sites)
        links = references(report)
        for name, method in methods.items():
            self.assertEqual([s for s in links[name] if s.endswith(".days")], [method], name)
            self.assertNotIn("receipt", links[name])
        for fmt in ("text", "html", "json", "sarif", "markdown"):
            self.assertNotIn("_paidInvoice", render(report, fmt))

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)

    def test_cohesion_in_both_directions(self):
        start = "\n".join(DISTANCES.splitlines()[:3]) + "\ndef receipt := 4\n"
        one = "def cost (m : Meter) := (id (m 5)).days 4 (let _bill := receipt; True.intro)"
        for extra, passed in (("", True), (" + m.days True.intro 2", False)):
            report = assess(
                {"Trip.lean": start + one + extra + "\n"}, policy=Policy(dependencies=2)
            )
            self.assertEqual(gate(report, thresholds={"cohesion": 100})["passed"], passed)
            self.assertNotIn("receipt", references(report)["cost"])
