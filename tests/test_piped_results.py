"""Follow the inputs on both sides of a call to a method on a result."""

import re
import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_returned_methods import HEADER, PROOF, VALUE
from tests.test_signature_order import locations, references

FACTORIES = (
    HEADER
    + """def Meter.current (m : Meter) : Meter := m
def Meter.step (m : Meter) (day : Nat := 1) : Meter := fun n => m n + day
def pack (day : Nat) : Meter := fun n => day + n
def tariff (n : Nat) (_sign : True) : Meter := fun v => n + v
def advance (_sign : True) (n : Nat) : Nat := n + 1
"""
)


def endings(expr):
    yield f"({expr}).fee"
    yield f"({expr}) |>.fee"
    yield f"let cost := {expr}; cost.fee"


def parameter_calls():
    """Applying a returned Meter takes us from Meter.fee to Nat.fee."""
    for item, extra in (
        ("make 4", 0),
        ("id (make 4)", 0),
        ("if true then make 4 else normal", 0),
        ("(make 4).current", 0),
        ("make (2+2)", 0),
        ("(make 4).step", 1),
        ("(make 4).step 1", 1),
        ("show Meter from make 4", 0),
    ):
        for suffix in ("", " 1"):
            expr = f"({item}){suffix}"
            owner, answer = ("Nat", 11 + extra) if suffix else ("Meter", 10 + extra)
            for form in (f"({expr}).fee", f"{expr} |>.fee", f"let cost := {expr}; cost.fee"):
                yield form, owner, answer, True


def factory_calls():
    """The receiver has proof and value arguments of its own."""
    tail = f"{VALUE} {PROOF}"
    first = f"{PROOF} {VALUE}"
    for prefix, owner, total in (
        (f"tariff {tail}", "Meter", 12),
        (f"advance {first}", "Nat", 13),
        (f"(tariff {tail}) {VALUE}", "Nat", 18),
        (f"(tariff {tail}).raiseBy 1", "Meter", 13),
        (f"tariff {tail} |>.raiseBy 1", "Meter", 13),
        (f"tariff {tail} |>.raiseBy {VALUE}", "Meter", 18),
        (f"let x := {VALUE}; tariff x {PROOF}", "Meter", 12),
        (f"if true then tariff {tail} else normal", "Meter", 12),
        (f"advance {first} + {VALUE}", "Nat", 19),
    ):
        for form in endings(prefix):
            yield form, owner, total, False
        if not prefix.startswith(("let ", "if ")):
            yield f"{prefix} |>.fee", owner, total, False


def examples():
    lines: list[str] = [*FACTORIES.splitlines()]
    guards = []
    owners = {}
    holes = []
    for i, (form, owner, total, parameter) in enumerate((*parameter_calls(), *factory_calls())):
        name = f"invoice{i}"
        args = f"{PROOF} {VALUE}" if owner == "Meter" else f"{VALUE} {PROOF}"
        header = " (make : Nat → Meter)" if parameter else ""
        line = f"def {name}{header} : Nat := {form} {args}"
        lines.append(line)
        for match in re.finditer(re.escape(VALUE), line):
            holes.append((len(lines), match.start() + VALUE.index("sorry") + 1))
        owners[name] = owner + ".fee"
        call = f"{name} pack" if parameter else name
        guards.append(f"#guard {call} == {total}")
    original = "\n".join(lines) + "\n"
    fixed = original.replace(VALUE, "6").replace(PROOF, "True.intro")
    return original, holes, owners, fixed + "\n".join(guards) + "\n"


def defaults():
    base = (
        FACTORIES
        + """def Meter.total (m : Meter) (extra : Nat) (_ok : True := by trivial) := m extra
def suffix := 2
"""
    )
    lines: list[str] = [*base.splitlines()]
    guards = []
    expected = []
    for j, first in enumerate(
        (f"tariff {VALUE} {PROOF}", f"pack {VALUE}", f"pack (suffix + {VALUE})")
    ):
        for k, entry in enumerate(
            (
                f"{first} |>.total suffix",
                f"({first}).total suffix",
                f"let item := {first}; item.total suffix",
                f"{first} |>.total suffix {PROOF}",
            )
        ):
            lines.append(f"def loan{j}_{k} := {entry}")
            expected.append((len(lines), lines[-1].index(VALUE) + VALUE.index("sorry") + 1))
            guards.append(f"#guard loan{j}_{k} == {10 if j == 2 else 8}")
    text = "\n".join(lines) + "\n"
    fixed = text.replace(VALUE, "6").replace(PROOF, "True.intro")
    return text, expected, fixed + "\n".join(guards) + "\n"


class PipedResults(unittest.TestCase):
    def verify(self, reader):
        program, expected, owners, fixed = examples()
        self.assertEqual((len(owners), len(expected)), (82, 128))
        clean = reader(fixed)
        self.assertTrue(gate(clean, fail_on="error")["passed"])
        self.assertEqual(clean["summary"]["checks"], len(owners))
        broken = reader(program, baseline=clean)
        self.assertEqual(locations(broken), expected)
        self.assertEqual(broken["summary"]["uncertain_regions"], 0)
        self.assertFalse(gate(broken, fail_on="error")["passed"])
        for report in (clean, broken):
            links = references(report)
            for name, owner in owners.items():
                self.assertEqual(
                    set(links[name]) & {"badge", "Meter.fee", "Nat.fee"}, {owner}, name
                )
        for fmt in ("text", "html", "json", "markdown", "sarif"):
            self.assertNotIn("_ticket", render(broken, fmt))

    def check_defaults(self, reader):
        text, expected, fixed = defaults()
        clean = reader(fixed)
        self.assertEqual(clean["summary"]["checks"], 12)
        self.assertTrue(gate(clean, fail_on="error")["passed"])
        report = reader(text, baseline=clean)
        self.assertEqual(locations(report), expected)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_ticket", render(report, "json"))
        for key, items in references(report).items():
            if key.startswith("loan"):
                origin = "tariff" if key.startswith("loan0") else "pack"
                self.assertEqual(set(items), {origin, "suffix", "Meter.total"})

    def test_source(self):
        self.check_defaults(source)
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.verify(evaluate)
        self.check_defaults(evaluate)
