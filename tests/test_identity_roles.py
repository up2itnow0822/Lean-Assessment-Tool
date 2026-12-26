"""Follow the core identity while respecting a shadowing type family."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

PRICES = """set_option linter.unusedVariables false
def stamp := 8
def permit (_ : id True) := 7
def cost (_ : id Nat) := 7
def describe (_ : id Prop) := 7
def unbox (_ : @id Prop True) := 7
def counted (_ : id (α := Prop) (a := True)) := 7
def viaPipe (_ : 7 |> (fun n => n = 7)) := 7
def viaApply (_ : (fun n => n = 7) <| 7) := 7
def zero := permit (by let _signed := stamp; exact sorry)
def one := cost (by exact sorry)
def two := describe (by exact sorry)
def three := unbox (by let _signed := stamp; exact sorry)
def four := counted (by let _signed := stamp; exact sorry)
def five := viaPipe (by let _signed := stamp; exact sorry)
def six := viaApply (by let _signed := stamp; exact sorry)
namespace Rates
def id (_ : Prop) : Type := Nat
def due (amount : id True) := amount
def calculate : Nat := due (by exact sorry)
def approved (_ : _root_.id True) := 9
def review := approved (by let _signed := stamp; exact sorry)
end Rates
def supplied (id : Prop → Type) (cost : id True) := cost
def finalRate : Nat := supplied (fun _ => Nat) (by exact sorry)

section
variable (id : Prop → Type)
def eachFee (price : id True) := price
def eachApproval (_ : _root_.id True) := 9
end
def feeValue : Nat := eachFee (fun _ => Nat) (by exact sorry)
def isApproved := eachApproval (by let _signed := stamp; exact sorry)
def convert : id (False → Nat) := by exact sorry
def witness : id (Nat → True) := by let _signed := stamp; exact sorry
"""


def wrapped():
    lines = ["set_option linter.unusedVariables false", "def code := 19"]
    for i, body in enumerate(
        [
            "X |> id",
            "id <| X",
            "(id) X",
            "(id (α := K)) X",
            "X |> _root_.id",
            "((@id K) X)",
            "(fun (x : _) => id x) X",
            "(fun (x : _) => x) <| X",
            "(fun (x : _) => x) X",
            "X |> (fun x => id x)",
            "(id X) |> id",
        ]
    ):
        prop = body.replace("X", "True").replace("K", "Prop")
        typ = body.replace("X", "Nat").replace("K", "Type")
        lines.append(f"def paid{i} : {prop} := by let _signed := code; exact sorry")
        lines.append(f"def cost{i} : {typ} := by exact sorry")
    return "\n".join(lines) + "\n"


class IdentityRoles(unittest.TestCase):
    def check_reader(self, reader):
        program_sites = [
            (i, line.index("sorry") + 1)
            for i, line in enumerate(PRICES.splitlines(), 1)
            if "sorry" in line and "_signed" not in line
        ]
        self.assertEqual(len(program_sites), 6)
        report = reader(PRICES)
        self.assertEqual(locations(report), program_sites)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertIn("convert", references(report))
        self.assertNotIn("witness", references(report))
        self.assertEqual(references(report)["Rates.due"], ["Rates.id"])
        self.assertFalse(any("stamp" in row for row in references(report).values()))
        for kind in ("json", "html", "text", "sarif", "markdown"):
            self.assertNotIn("_signed", render(report, kind))

        source = wrapped()
        wrapped_report = reader(source)
        self.assertEqual(
            locations(wrapped_report),
            [
                (i, s.index("sorry") + 1)
                for i, s in enumerate(source.splitlines(), 1)
                if s.startswith("def cost")
            ],
        )
        self.assertEqual(wrapped_report["summary"]["proofs_excluded"], 11)
        self.assertNotIn("_signed", render(wrapped_report, "json"))

    def test_source(self):
        self.check_reader(lambda text: assess({"Identity.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_reader(evaluate)
