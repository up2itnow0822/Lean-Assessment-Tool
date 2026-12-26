"""Follow omitted and supplied arguments when mapping functions over collections."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

RATES = """abbrev Price := True → Nat → Nat
abbrev Total := Nat → True → Nat
def localFare : Price := fun _ km => km + 3
def route : List Price := [localFare]
def rate : Option Price := some localFare
def batch : Array Price := #[localFare]
def nightly : Vector Price 1 := #v[localFare]
def fee (p : Price) (extra : Nat := 2) (km : Nat) (proof : True) : Nat := extra + p proof km
def swap : Price → Total := fun p km h => p h km
def add (extra : Nat) (p : Price) : Total := fun km h => extra + p h km
def keep {α : Type} (item : α) := item
def receipt := 45
"""

FEES = (
    ("route.map (fun f => fee f)", 11),
    ("route.map (fun f => fee f 4)", 13),
    ("route.map (fun f => @fee f 4)", 13),
    ("route.map (fun f => fee f (extra := 4))", 13),
    ("route.map (fee · 4)", 13),
    ("route.map (add 2)", 11),
    ("route.map (add (extra := 4))", 13),
    ("route.map (fun f => let g := swap f; g)", 9),
    ("route.map (fun f => keep (swap f))", 9),
    ("route.map (id swap)", 9),
    ("route.map (fun f => f |> swap)", 9),
    ("route.map (fun f => swap <| f)", 9),
    ("route.map (fun f => (fun km h => f h km : Total))", 9),
    ("route.map (fun f km h => let v := f h km; v)", 9),
    ("route.map (fun f => fun km h => (swap f) km h)", 9),
    ("route.map (swap ∘ id)", 9),
    ("route.map (fun f => (id ∘ swap) f)", 9),
    ("route.map (fun f => if true then swap f else swap localFare)", 9),
    ("route.filterMap (fun f => some (fee f 4))", 13),
    ("route.flatMap (fun f => [fee f 4])", 13),
)


def carriers():
    for expr, total in FEES:
        yield expr, "sum", total, True
    yield "rate.bind (fun f => some (fee f 4))", "getD 0", 13, True
    yield "rate.map (fun f => fee f 4)", "getD 0", 13, True
    yield "batch.map (add 2)", "sum", 11, True
    yield "nightly.map (add 2)", "toList.sum", 11, True
    yield "route.filterMap some", "sum", 9, False
    yield "route.flatMap (fun f => [f])", "sum", 9, False
    yield "rate.bind (fun f => some f)", "getD 0", 9, False
    yield "route.map (fun f => id f)", "sum", 9, False


def programs(repaired):
    lines: list[str] = [*RATES.splitlines()]
    amount = "6" if repaired else "(by exact sorry)"
    proof = "True.intro" if repaired else "(let _receiptProof := receipt; sorry)"
    missing = []
    for i, (expr, final, total, swapped) in enumerate(carriers()):
        args = f"{amount} {proof}" if swapped else f"{proof} {amount}"
        call = f"(({expr}).map (fun f => f {args})).{final}"
        name = f"price{i}"
        lines.append(f"def {name} : Nat := {call}")
        if repaired:
            lines.append(f"#guard {name} == {total}")
        else:
            missing.append((len(lines), lines[-1].index(amount) + 11))
        lines.append(f"def {name}Seat (n : Fin ({call})) := n.val")
        if not repaired:
            missing.append((len(lines), lines[-1].index(amount) + 11))
    return "\n".join(lines) + "\n", missing


class MappedAmounts(unittest.TestCase):
    def check_reader(self, reader):
        fixed = reader(programs(True)[0])
        self.assertEqual(fixed["summary"]["checks"], 28)
        self.assertTrue(gate(fixed, fail_on="error")["passed"])
        text, expected = programs(False)
        broken = reader(text, baseline=fixed)
        self.assertEqual(len(expected), 56)
        self.assertEqual(locations(broken), expected)
        self.assertFalse(gate(broken, fail_on="error")["passed"])
        self.assertFalse(any("receipt" in group for group in references(broken).values()))
        for fmt in ("text", "html", "json", "sarif", "markdown"):
            self.assertNotIn("_receiptProof", render(broken, fmt))

    def test_security_threshold_sees_only_the_program_argument(self):
        # Only refer to the API. No process is started.
        start = RATES + "def cost := ((rate.map (fun p => fee p 4)).map (fun f => "
        end = ")).getD 0\n"
        clean = source(start + "f 6 True.intro" + end)
        for args, passed in (
            ("f (let _runner := IO.Process.run; 6) True.intro", False),
            ("f 6 (let _reviewer := IO.Process.run; sorry)", True),
        ):
            result = source(start + args + end, baseline=clean)
            self.assertEqual(gate(result, thresholds={"security": 100})["passed"], passed)
            hits = [d for d in result["findings"] if d["rule"] == "SEC004"]
            self.assertEqual(len(hits), int(not passed))
            self.assertNotIn("_reviewer", render(result, "json"))

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)
