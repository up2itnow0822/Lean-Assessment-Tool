"""A mapped function can accept its approval and mileage in a new order."""

import shutil
import unittest
from itertools import product

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

CARRIERS = (
    "base.map convert",
    "base.map convert |>.map id",
    "base.map (convert ·)",
    "base.map (fun r => convert r)",
    "base.map (fun r => (convert r : Other))",
    "base.map (fun _ => convert byAir)",
    "base.map (fun r x h => r h x)",
    "base.map (fun r => fun x h => r h x)",
    "List.map convert base",
    "base |> List.map convert",
    "base |>.map convert",
    "(base.map convert).reverse",
    "base.reverse.map convert",
    "let rev := base.map convert; rev",
    "let rev := List.map convert base; rev",
    "let id := convert; base.map id",
    "let flip : Rate → Other := convert; base.map flip",
)

RESULT = """abbrev Meter := Nat → Nat
def Meter.days (_ : Meter) : Nat := 9
def Nat.days (n : Nat) : Nat := n + 3
def read (m : Meter) : Nat := (m 5).days
def obligation (m : Meter) (i : Fin ((m 5).days)) : Nat := i.val
def later (m : Meter) : Nat := let stored := m; (stored 5).days
def direct (f : Nat → Nat) : Nat := (f 5).days
def bound (f : Nat → Nat) (i : Fin ((f 5).days)) : Nat := i.val
#guard later id == 8
#guard direct id == 8
#guard bound id ⟨1, by decide⟩ == 1
#guard read id == 8
#guard obligation id ⟨1, by decide⟩ == 1
"""


def carriers():
    for expr in CARRIERS:
        yield expr, "sum"
        if ".reverse" not in expr:
            yield expr.replace("List.map", "Option.map").replace("base", "possible"), "getD 0"


def deliveries(done):
    rows: list[str] = [
        "abbrev Rate := True → Nat → Nat",
        "abbrev Other := Nat → True → Nat",
        "def byAir : Rate := fun _ x => x + 1",
        "def base : List Rate := [byAir]",
        "def possible : Option Rate := some byAir",
        "def convert : Rate → Other := fun f x h => f h x",
        "def referenceId := 15",
    ]
    expected = []
    miles = "6" if done else "sorry"
    paid = "True.intro" if done else "(let _receipt := referenceId; sorry)"
    for (expr, use), bound in product(carriers(), (False, True)):
        setup, _, value = expr.rpartition("; ")
        call = f"(({value}).map (fun f => f {miles} {paid})).{use}"
        if setup:
            call = f"{setup}; {call}"
        body = f"(i : Fin ({call})) := i.val" if bound else f": Nat := {call}"
        name = f"charge{len(rows)}"
        rows.append(f"def {name} {body}")
        if not done:
            expected.append((len(rows), rows[-1].index("sorry") + 1))
        elif not bound:
            rows.append(f"#guard {name} == 7")
    return "\n".join(rows) + "\n", expected


class MappedRates(unittest.TestCase):
    def check_reader(self, reader):
        complete = reader(deliveries(True)[0])
        self.assertEqual(complete["summary"]["checks"], 32)
        self.assertFalse(locations(complete))
        text, expected = deliveries(False)
        report = reader(text, baseline=complete)
        self.assertEqual(len(expected), 64)
        self.assertEqual(locations(report), expected)
        self.assertFalse(gate(report, fail_on="error")["passed"])
        self.assertFalse(any("referenceId" in refs for refs in references(report).values()))
        for fmt in ("json", "text", "html", "sarif", "markdown"):
            self.assertNotIn("_receipt", render(report, fmt))

        usage = reader(RESULT)
        self.assertEqual(usage["summary"]["checks"], 5)
        self.assertFalse(locations(usage))
        for name in ("read", "obligation", "later", "direct", "bound"):
            refs = references(usage)[name]
            self.assertNotIn("Meter.days", refs)
            if reader is evaluate or name in ("direct", "bound"):
                self.assertIn("Nat.days", refs)

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)
