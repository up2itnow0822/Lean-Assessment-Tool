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


INVENTORY = (
    HEADER
    + """abbrev Cash := Nat → Nat
def Cash.fee (m : Cash) (n : Nat) (_ok : True) := m n + 100
def Meter.toCash (m : Meter) : Cash := m
def refund (m : Meter) : Cash := m
def change : Cash := refund normal
def meters : List Meter := [normal]
def credit : Option Meter := some normal
def entries : Array Meter := #[normal]
def unitCosts : Vector Meter 1 := #v[normal]
abbrev Ledger := List Meter
def ledger : Ledger := meters
def selling := true
"""
)


def lookups():
    """Supply the getter first, then apply the returned callable independently."""
    for call in (
        "meters.head (α := Meter) (by decide)",
        "meters.head (by decide) (α := Meter)",
        "@List.head Meter meters (by decide)",
        "List.head (as := meters) (by decide)",
        "(meters.head) (by decide)",
        "let f := meters.head; f (by decide)",
        "meters.reverse.headD normal",
        "meters.toArray.back (by decide)",
        "entries.toList.head (by decide)",
        "entries.back",
        "unitCosts.head",
        "unitCosts.back",
        "unitCosts.get ⟨0,by decide⟩",
        "unitCosts.getD 0 normal",
        "ledger[0]",
        "ledger.headD normal",
        "(meters.map (fun f => id f)).headD normal",
        "(meters.map (fun f => relay f)).headD normal",
        "(meters.map (fun f => let saved := f; saved)).headD normal",
        "(meters.map (fun f => if selling then f else normal)).headD normal",
        "(meters.filterMap (fun f => some f)).headD normal",
        "(meters.flatMap (fun f => [f])).headD normal",
    ):
        yield call, "Meter"
    for call in (
        "meters.head!.toCash",
        "meters.getLastD (α := Cash) normal",
        "credit.getD (α := Cash) normal",
        "meters.get (α := Cash) ⟨0, by decide⟩",
        "entries.back (α := Cash) (by decide)",
        "(meters.map (fun f => (f : Cash))).headD change",
        "(meters.map (fun f => show Cash from f)).headD change",
        "(meters.filterMap (fun f => some (refund f))).headD change",
        "(meters.flatMap (fun f => [refund f])).headD change",
    ):
        yield call, "Cash"
    for coll, select in (
        ("meters", ".head (by decide)"),
        ("credit", ".get (by decide)"),
        ("entries", ".back (by decide)"),
        ("unitCosts", "[0]"),
    ):
        for mapper, owner in (
            ("(β := Cash) id", "Cash"),
            ("(β := Meter) refund", "Meter"),
            ("(α := Meter) (β := Cash) (fun f => f)", "Cash"),
            ("(β := Cash) (fun _ => normal)", "Cash"),
        ):
            yield f"({coll}.map {mapper}){select}", owner
    yield "(@List.map Meter Cash id meters).head (by decide)", "Cash"
    yield "(List.map (β := Cash) id meters).head (by decide)", "Cash"


def fares(value, proof, checks=False):
    lines: list[str] = [*INVENTORY.splitlines()]
    expected = []
    methods = {}
    for i, (expr, owner) in enumerate(lookups()):
        # Without grouping, Array.back still accepts its defaulted proof.
        full = expr + " (by decide)" if expr == "entries.back" else expr
        lines.append(f"def tariff{i} := {expr}")
        # Exercise direct use, a full application, then top-level and local bindings.
        for j, call in enumerate(
            (
                f"({expr})",
                f"(({expr}) 2)",
                f"({full} 2)",
                f"tariff{i}",
                f"let saved := ({expr}); saved",
            )
        ):
            method = "Nat" if j in (1, 2) else owner
            args = (proof, value) if method == "Meter" else (value, proof)
            name = f"bill{i}x{j}"
            methods[name] = method + ".fee"
            lines.append(f"def {name} : Nat := {call}.fee {' '.join(args)}")
            if value != "5":
                mark = "sorry" if value == VALUE else "IO.Process.output"
                expected.append((len(lines), lines[-1].index(value) + value.index(mark) + 1))
            if checks:
                price = {"Nat": 8, "Meter": 6, "Cash": 106}[method]
                lines.append(f"#guard {name} == {price}")
    return "\n".join(lines) + "\n", expected, methods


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

    def check_fares(self, read):
        clean, _, owners = fares("5", "True.intro", True)
        original = read(clean)
        self.assertEqual(original["summary"]["checks"], len(owners))
        self.assertFalse(any(f["rule"] == "COR011" for f in original["findings"]))
        self.assertEqual(locations(original), [])
        private = "(let _ticket := IO.Process.output; True.intro)"
        sensitive = "(let _charge := IO.Process.output; 5)"
        for value, proof in ((VALUE, PROOF), ("5", private), (sensitive, "True.intro")):
            program, expected, _ = fares(value, proof, value != VALUE)
            report = read(program, original)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            links = references(report)
            for name, method in owners.items():
                self.assertEqual(
                    set(links[name]) & {"badge", "Meter.fee", "Cash.fee", "Nat.fee"}, {method}, name
                )
            sites = [
                (f["line"], f["column"])
                for f in report["findings"]
                if f["rule"] in {"SEC004", "COR001"}
            ]
            self.assertEqual(sites, expected)
            if value == "5":
                self.assertEqual(report["score"]["dimensions"], original["score"]["dimensions"])
                self.assertEqual(references(report), references(original))
            else:
                self.assertFalse(
                    gate(report, fail_on="error", thresholds={"security": 100})["passed"]
                )
            for fmt in ("html", "text", "json", "markdown", "sarif"):
                self.assertNotIn("_ticket", render(report, fmt))

    def test_selected_methods(self):
        self.check_fares(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_selected_methods_lean(self):
        self.check_fares(evaluate)

    def test_source(self):
        self.verify(source)
        self.check_operations(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)
        self.check_operations(evaluate)
