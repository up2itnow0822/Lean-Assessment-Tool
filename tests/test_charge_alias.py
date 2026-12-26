"""Keep the roles of a function type distinct from a value of that type."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

TYPES = """abbrev Charge := True → Nat → Nat
abbrev Invoice := Charge
def reduce : Charge := fun _ n => n + 3
"""
CASES = (
    ("", "reduce X"),
    ("(f : Charge)", "f X"),
    ("(f : Invoice)", "f X"),
    ("(fees : List Charge)", "fees.headD reduce X"),
    ("(fees : List Invoice)", "(fees.map (fun f => f X)).sum"),
    ("(fees : List Invoice)", "(fees |>.map (fun f => f X)).sum"),
    ("", "let f : Charge := reduce; f X"),
    ("", "(fun (f : Invoice) => f X) reduce"),
    ("", "let fs : Array Invoice := #[reduce]; fs |>.getD 0 reduce X"),
    ("", "let fs : Option Charge := some reduce; fs |>.getD reduce X"),
)


def make(reverse=False, repaired=False, imports=False):
    header = TYPES
    if reverse:
        header = header.replace("True → Nat", "Nat → True").replace("fun _ n", "fun n _")
    lines: list[str] = ["import Gateway"] if imports else [*header.splitlines()]
    lines.append("def auditNumber : Nat := 46")
    proof = "(let _auditTag := auditNumber; sorry)"
    number = "6" if repaired else "sorry"
    args = f"{number} {proof}" if reverse else f"{proof} {number}"
    sites = []
    for fields, expression in CASES:
        body = expression.replace("X", args)
        for result in (f": Nat := {body}", f"(i : Fin ({body})) := i.val"):
            lines.append(f"def item{len(lines)} {fields} {result}")
            if not repaired:
                at = lines[-1].index("sorry") if reverse else lines[-1].rindex("sorry")
                sites.append((len(lines), at + 1))
    guard = "6 True.intro" if reverse else "True.intro 6"
    lines.append(f"#guard reduce {guard} == 9")
    return "\n".join(lines) + "\n", sites, header


SHADOW = (
    TYPES
    + """namespace Store
abbrev Invoice : Type := Nat → True → Nat
def charge (f : Invoice) : Nat := f sorry (let _auditTag := 2; sorry)
def checkout (f : Charge) : Nat := f (let _auditTag := 2; sorry) sorry
end Store
def outside (f : Invoice) : Nat := f (let _auditTag := 2; sorry) sorry
abbrev Signed := Nat → True
def evidence : Signed := fun _ => (let _auditTag := 2; sorry)
def through (f : Invoice) (Invoice : Type) (_ : Invoice) : Nat :=
  f (let _auditTag := 2; sorry) sorry
"""
)


QUANTIFIED = """def Universal := ∀ p : Prop, p → p
def Transform := ∀ p : Type, p → p
def Shared := (p : Prop) → p → p
def Data := (p : Type) → p → p
def certificate : Universal := (let _auditTag := 6; sorry)
def change : Transform := sorry
def recordProof : Shared := (let _auditTag := 7; sorry)
def build : Data := sorry
def mix (_ : Universal) (_ : Transform) := 3
def mixed : Nat := mix (let _auditTag := 8; sorry) sorry
def identity : Data := fun _ n => n
#guard identity Nat 8 == 8
"""


class ChargeAlias(unittest.TestCase):
    def verify(self, report, expected):
        self.assertEqual(locations(report), expected)
        for fmt in ("json", "text", "html", "markdown", "sarif"):
            self.assertNotIn("_auditTag", render(report, fmt))

    def check(self, reader):
        for reverse in (False, True):
            text, expected, _ = make(reverse)
            report = reader(text)
            self.verify(report, expected)
            self.assertEqual(report["summary"]["checks"], 1)
            self.assertFalse(any("auditNumber" in row for row in references(report).values()))
            self.assertFalse(gate(report, fail_on="error")["passed"])
            repaired = reader(make(reverse, True)[0], baseline=report)
            self.verify(repaired, [])
            self.assertTrue(gate(repaired, fail_on="error")["passed"])
            self.assertEqual(references(repaired), references(report))
        report = reader(SHADOW)
        self.verify(
            report,
            [
                (n, line.rindex("sorry") + 1 if n != 6 else line.index("sorry") + 1)
                for n, line in enumerate(SHADOW.splitlines(), 1)
                if n in (6, 7, 9, 13)
            ],
        )
        self.assertNotIn("evidence", references(report))
        report = reader(QUANTIFIED)
        sites = [
            (n, line.rindex("sorry") + 1)
            for n, line in enumerate(QUANTIFIED.splitlines(), 1)
            if n in (6, 8, 10)
        ]
        self.verify(report, sites)
        self.assertEqual(report["summary"]["checks"], 1)
        self.assertTrue({"certificate", "recordProof"}.isdisjoint(references(report)))

    def test_public_imports(self):
        for reverse in (False, True):
            text, expected, header = make(reverse, imports=True)
            files = {
                "Check.lean": text,
                "Gateway.lean": "module\npublic import Charges\n",
                "Charges.lean": "module\npublic section\n" + header + "end\n",
            }
            self.verify(assess(files), expected)
            self.verify(assess(dict(reversed(files.items()))), expected)

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check(evaluate)
