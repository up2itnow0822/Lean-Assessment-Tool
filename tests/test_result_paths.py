"""Selecting a value must not turn a proof input into an unfinished calculation."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

RECEIVERS = """set_option linter.unusedVariables false
def True.ship (_ok : True) (fee : Nat) : Nat := fee + 1
def paid := (True.intro).ship sorry
def paid2 := (by exact True.intro : True).ship sorry
def paid3 := ((by exact True.intro) : True).ship sorry
def paid4 := let base := 1; (Eq.refl Nat).mp (base + sorry)
def paid5 (b : Bool) := if b then (rfl : Nat = Nat).mp sorry else (rfl : Nat = Nat).mpr 7
def checkReceiver := Eq.refl (1,2).1
def checkReceiver2 := (Eq.refl (1,2).1)
structure Label where
  fee : Nat
def Label.ship (r : Label) (n : Nat) : Nat := n + r.fee
def order : Label := ⟨4⟩
def standard := (order).ship 2
def override (order : True) := (order).ship 2
def explicit := (_root_.True.intro).ship 2
namespace Local
def True.intro : Label := ⟨5⟩
def boxed := (True.intro).ship 2
def regular := (_root_.True.intro).ship 2
end Local
#guard standard == 6
#guard override True.intro == 3
#guard explicit == 3
#guard Local.boxed == 7
#guard Local.regular == 3
"""

PREAMBLE = """set_option linter.unusedVariables false
def auditCode := 25
"""
PROOF = "(by let _checkDetail := auditCode; exact sorry)"
MISSING = "(by exact sorry)"


def subjects():
    for pat, ctor in product(["match", "let"], ["PProd.mk", ".mk"]):
        for template in ["(snd := n) (fst := h)", "(snd := n) h", "(fst := h) (snd := n)"]:
            pair = f"{ctor} {template}"
            body = f"match b with | {pair} => " if pat == "match" else f"let ({pair}) := b; "
            yield body + "h", body + "n"
    for owner in ("Subtype.mk", ".mk"):
        body = f"match entry with | {owner} (property := h) (val := x) => "
        yield body + "h", body + "x"
    for template in [
        "if fast then a else a",
        "let t := a; t",
        "(fun x => x) a",
        "id (if fast then a else a)",
        "match fast with | true => a | false => a",
        "(if fast then PLift.up a else PLift.up a).down",
        "(if fast then b else b).field",
        "(if fast then [b] else [b]).head!.field",
        "(packets.getD 0 b).field",
        "((packets).getD 0 b).field",
        "(List.getD packets 0 b).field",
        "(packets.head?.getD b).field",
        "((some b).getD b).field",
        "(List.headD packets b).field",
        "(packets.headD b).field",
    ]:

        def result(operand, field, template=template):
            expr = template.replace(" a", " " + operand).replace("field", field)
            return f"match ({expr}) with | chosen => chosen"

        yield result("p", "fst"), result("n", "snd")


def packages(fixed=False):
    lines = [PREAMBLE.rstrip()]
    arg = "(fast : Bool) (p : True) (n : Nat) (b : PProd True Nat)"
    arg += " (entry : Subtype (fun _ : Nat => True)) (packets : List (PProd True Nat))"
    for i, (proof, amount) in enumerate(subjects()):
        lines += [
            f"def shipment{i} {arg}",
            f"    (_ok : {PROOF} = ({proof}))",
            f"    (_qty : {'n' if fixed else MISSING} = ({amount})) : Nat := n + 1",
        ]
        if fixed:
            lines.append(
                f"#guard shipment{i} true True.intro 6 ⟨True.intro,6⟩ ⟨6,True.intro⟩ [⟨True.intro,6⟩] rfl rfl == 7"
            )
    return "\n".join(lines) + "\n"


def invoices(fixed=False):
    lines = [PREAMBLE.rstrip()]
    for i, name in enumerate(["id", "some", "regular", "id", "some"]):
        section = i >= 3
        callback = f"({name} : Nat → Nat)"
        if section:
            lines.extend(["section", f"variable {callback}"])
        lines.extend(
            [
                f"def estimate{i} {'' if section else callback} (base : Nat) (rate : Nat := base)",
                f"    (fixed : {name} rate = rate) (approved : True) (fee : Nat) : Nat := base + rate + fee",
            ]
        )
        if section:
            lines.append("end")
        lines.extend(
            [
                f"def order{i} : Nat :=",
                f"  let settle := estimate{i} (fun x => x) (fixed := rfl)",
                f"  settle 4 {PROOF} {'5' if fixed else MISSING}",
            ]
        )
        if fixed:
            lines.append(f"#guard order{i} == 13")
    return "\n".join(lines) + "\n"


class ResultPaths(unittest.TestCase):
    def check_reader(self, reader):
        for make in (packages, invoices):
            text = make()
            expected = [
                (i, s.index(MISSING) + MISSING.index("sorry") + 1)
                for i, s in enumerate(text.splitlines(), 1)
                if MISSING in s
            ]
            pending = reader(text)
            fixed = reader(make(True), pending)
            self.assertEqual(locations(pending), expected)
            self.assertEqual(locations(fixed), [])
            self.assertEqual(fixed["summary"]["checks"], len(expected))
            self.assertFalse(fixed["summary"].get("unconfirmed_checks"))
            self.assertFalse(gate(pending, fail_on="error")["passed"])
            self.assertTrue(gate(fixed, fail_on="error")["passed"])
            for report in (pending, fixed):
                self.assertEqual(report["summary"]["uncertain_regions"], 0)
                self.assertFalse(any("auditCode" in names for names in references(report).values()))
                for fmt in ("json", "text", "markdown", "html", "sarif"):
                    self.assertNotIn("_checkDetail", render(report, fmt))
        report = reader(RECEIVERS)
        self.assertEqual(
            locations(report),
            [
                (i, line.index("sorry") + 1)
                for i, line in enumerate(RECEIVERS.splitlines(), 1)
                if "sorry" in line
            ],
        )
        self.assertEqual(report["summary"]["proofs_excluded"], 2)
        for name in ("paid", "paid2", "paid3"):
            self.assertEqual(references(report)[name], ["True.ship"])
        links = references(report)
        self.assertEqual(links["standard"], ["Label.ship", "order"])
        self.assertEqual(links["override"], ["True.ship"])
        self.assertEqual(links["Local.boxed"], ["Label.ship", "Local.True.intro"])
        self.assertEqual(links["Local.regular"], ["True.ship"])
        self.assertEqual(report["summary"]["checks"], 5)

    def test_source(self):
        self.check_reader(
            lambda text, baseline=None: assess({"Readings.lean": text}, baseline=baseline)
        )

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_reader(evaluate)
