"""Use the receiver type after each call, including calls on returned functions."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

HEADER = """abbrev Meter := Nat → Nat
def badge := 27
def normal : Meter := fun n => n + 1
def fixed (m : Meter) (n : Nat) : Nat := m n
def Meter.raiseBy (m : Meter) (k : Nat) : Meter := fun i => m i + k
def Meter.fee (m : Meter) (_ok : True) (n : Nat) := m n
def Nat.fee (base n : Nat) (_ok : True) := base + n
def relay {α : Type} (x : α) : α := x
"""
VALUE = "(by exact sorry)"
PROOF = "(let _ticket := badge; sorry)"


def selections():
    yield "normal.current", "Meter", 6
    yield "normal.step", "Meter", 7
    yield "(normal.step) 2", "Nat", 9
    yield "normal.step 2", "Meter", 8
    yield "let saved := normal.step; saved", "Meter", 7
    for call in (
        "[normal].head (by decide)",
        "List.head [normal] (by decide)",
        "[normal].getLast (by decide)",
        "[normal].get ⟨0, by decide⟩",
        "[normal].headD m",
        "present.getD m",
        "(some normal).get (by decide)",
        "#[normal].back (by decide)",
        "first.head (by decide)",
        "first.headD m",
    ):
        yield call, "Meter", 6
        # The proof or fallback completes the getter. A further argument
        # consumes the returned function even without separate parentheses.
        yield call + " 2", "Nat", 8
        yield "(" + call + ") 2", "Nat", 8


def mapped_meters():
    # Cash and Meter reduce to the same function type but their methods
    # put the proof in different positions. Check both before applying and after.
    for collection, owner in (
        ("first.map id", "Meter"),
        ("first.filter fun _ => true", "Meter"),
        ("first.map relay", "Meter"),
        ("first.map (fun f => f)", "Meter"),
        ("first.map (fun _ => normal)", "Meter"),
        ("first.map (fun (f : Meter) => f.current)", "Meter"),
        ("List.map id [normal]", "Meter"),
        ("first.map Meter.current", "Meter"),
        ("first.map Meter.shift", "Cash"),
        ("first.map forward", "Cash"),
        ("first.map (fun f => forward f)", "Cash"),
        ("first.map (fun (f : Cash) => f)", "Cash"),
        ("first.map (fun (f : Meter) => f.shift)", "Cash"),
        ("first.map (fun _ => weekly)", "Cash"),
        ("reversed.map id", "Cash"),
        ("reversed.map relay", "Cash"),
        ("first.map (fun (f : Meter) => f.shift) |>.map id", "Cash"),
    ):
        term = f"({collection}).head (by decide)"
        yield term, owner, 6
        yield term + " 2", "Nat", 8
    for term in (
        "first[0]",
        "first[0]!",
        "stored.head (by decide)",
        "(present.map id).getD normal",
    ):
        yield term, "Meter", 6
        yield term + " 2", "Nat", 8


def rates():
    lines: list[str] = [*HEADER.splitlines()]
    lines.extend(
        [
            "def Meter.step (m : Meter) (k : Nat := 1) : Meter := fun n => m n + k",
            "def Meter.current (m : Meter) : Meter := m",
            "def present : Option Meter := some normal",
            "def first : List Meter := [normal]",
            "def stored := [normal]",
            "abbrev Cash := Nat → Nat",
            "def Cash.fee (m : Cash) (n : Nat) (_ok : True) := m n",
            "def forward (m : Meter) : Cash := m",
            "def Meter.shift (m : Meter) : Cash := m",
            "def weekly : Cash := forward normal",
            "def reversed : List Cash := [weekly]",
        ]
    )
    expected = []
    owners = {}
    checks = []
    forms = (
        ("m.raiseBy 2", "Meter", 7),
        ("(m.raiseBy 2).current", "Meter", 7),
        ("(m.current).raiseBy 1", "Meter", 6),
        ("m.current.current", "Meter", 5),
        ("m.current 1", "Nat", 6),
        # Grouping fills the default before the next argument is supplied.
        ("m.step 3", "Meter", 8),
        ("(m.step) 3", "Nat", 9),
        ("(m.step 2) 3", "Nat", 10),
        ("(Meter.step m) 3", "Nat", 9),
        ("(relay m.step) 3", "Nat", 9),
        ("(m.step (k := 2)) 3", "Nat", 10),
        ("(m.step 2).current 3", "Nat", 10),
        ("(m.raiseBy 1).raiseBy 2", "Meter", 8),
        ("if active then m else normal", "Meter", 5),
        ("if active then normal else m", "Meter", 6),
        ("(m, 4).1", "Meter", 5),
        ("(m, 4).2", "Nat", 9),
        ("(m : Meter) 3", "Nat", 8),
        ("(relay m) 3", "Nat", 8),
        ("relay m 3", "Nat", 8),
        ("m.raiseBy 2 3", "Nat", 10),
        ("Meter.raiseBy m 2 3", "Nat", 10),
        ("fixed m 3", "Nat", 8),
        ("1 + m 3", "Nat", 9),
        ("m 3 + (1 : Nat)", "Nat", 9),
        ("m 3 + (n + 1)", "Nat", 11),
        ("m n * 2 - n", "Nat", 7),
        ("m n % n", "Nat", 5),
        ("let cost := m.raiseBy 2 3; cost", "Nat", 10),
        *selections(),
        *mapped_meters(),
    )
    for i, (term, owner, expected_fee) in enumerate(forms):
        args = (VALUE, PROOF) if owner in {"Nat", "Cash"} else (PROOF, VALUE)
        name = f"fare{i}"
        lines.append(f"def {name} (m : Meter) (n : Nat) (active : Bool) : Nat :=")
        lines.append(f"  ({term}).fee {' '.join(args)}")
        expected.append((len(lines), lines[-1].index(VALUE) + VALUE.index("sorry") + 1))
        owners[name] = owner + ".fee"
        checks.append(f"#guard {name} id 2 true == {expected_fee}")
    draft = "\n".join(lines) + "\n"
    repaired = draft.replace(VALUE, "5").replace(PROOF, "True.intro") + "\n".join(checks) + "\n"
    return draft, expected, owners, repaired


def operations():
    # Mention an operation as a value. The test never starts a process.
    program = "(let _operation := IO.Process.output; 5)"
    proof = "(let _approval := IO.Process.output; True.intro)"
    return (
        HEADER
        + f"""def entry (m : Meter) := (m.raiseBy 2 3).fee {program} True.intro
def exitFee (m : Meter) := (m.raiseBy 2 3).fee 5 {proof}
#guard entry id == 10
#guard exitFee id == 10
"""
    )


class ReturnedMethods(unittest.TestCase):
    def verify(self, read):
        draft, expected, owners, repaired = rates()
        base = read(repaired)
        self.assertEqual(locations(base), [])
        self.assertEqual(base["summary"]["checks"], len(expected))
        result = read(draft, base)
        self.assertEqual(locations(result), expected)
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        self.assertFalse(gate(result, fail_on="error")["passed"])
        for report in (base, result):
            links = references(report)
            for name, owner in owners.items():
                self.assertEqual(
                    set(links[name]) & {"badge", "Meter.fee", "Cash.fee", "Nat.fee"}, {owner}, name
                )
        for fmt in ("html", "text", "json", "markdown", "sarif"):
            self.assertNotIn("_ticket", render(result, fmt))

    def check_operations(self, read):
        result = read(operations())
        self.assertEqual(locations(result), [])
        self.assertEqual(result["summary"]["checks"], 2)
        self.assertFalse(gate(result, thresholds={"security": 100})["passed"])
        warned = [
            (f["declaration"], f["column"]) for f in result["findings"] if f["rule"] == "SEC004"
        ]
        self.assertEqual(
            warned, [("entry", operations().splitlines()[8].index("IO.Process.output") + 1)]
        )
        self.assertNotIn("_approval", render(result, "json"))

    def test_source(self):
        self.verify(source)
        self.check_operations(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)
        self.check_operations(evaluate)
