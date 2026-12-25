"""Missing prices after proof arguments, including a saved local predicate."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

HELPERS = """set_option linter.unusedVariables false
def sameAmount {α : Sort u} (left right : α) : Prop := left = right
def frozen {α : Sort u} (x : α) : α := x
def code := 81
def surcharge := 5
"""

TYPES = [
    "sameAmount fee 7",
    "(fun z => sameAmount z 7) fee",
    "(fun z => sameAmount 7 z) fee",
    "(fun z => sameAmount z z) (frozen fee)",
    "(fun z => sameAmount (left := z) (right := z)) fee",
    "(fun z => frozen z = 7) fee",
    "(let x := sameAmount; x fee 7)",
    "(let x := @sameAmount; x 7 fee)",
    "(let x := sameAmount; let y := x; y fee 7)",
    "(let x := frozen; x fee = 7)",
    "(let x := fun z => sameAmount z 7; x fee)",
    "(let x := fun z => z = 7; x fee)",
    "(let x := sameAmount; let y := fun z => x z 7; y fee)",
    "id (a := fee) = 7",
    "Option.some (val := fee) = some 7",
    "List.replicate (a := fee) (n := 1) = [7]",
    "Prod.mk (snd := fee) (fst := 7) = (7,7)",
    "if False then False else if True then fee = 7 else False",
    "(if False then 0 else if False then 2 else fee) = 7",
]
PRIVATE = "(by let _accountMemo := code; exact sorry)"
AMOUNT = "(by exact sorry)"


def charges():
    rows = list[str](HELPERS.splitlines())
    missing = []
    for i, form in enumerate(TYPES):
        evidence = "(by rfl : " + form.replace("fee", "7") + ")"
        item = f"  addCharge {PRIVATE} {AMOUNT}"
        missing.append((len(rows) + 4, item.rindex("sorry") + 1))
        rows.extend(
            [
                f"def post{i} (base : Nat) (fee : Nat := base) (confirm : {form}) "
                "(_approved : True) (more : Nat) := base + fee + more",
                f"def net{i} : Nat :=",
                f"  let addCharge := post{i} (confirm := {evidence})",
                item,
            ]
        )
    return "\n".join(rows) + "\n", missing


class SavedDomains(unittest.TestCase):
    def verify(self, scan):
        source, missing = charges()
        fixed = source.replace(AMOUNT, "(by exact surcharge)") + "".join(
            f"#guard net{i} == 19\n" for i in range(len(TYPES))
        )
        before = scan(source, None)
        after = scan(fixed, before)
        self.assertEqual(locations(before), missing)
        self.assertEqual(locations(after), [])
        self.assertFalse(gate(before, fail_on="error")["passed"])
        self.assertTrue(gate(after, fail_on="error")["passed"])
        self.assertEqual(after["comparison"]["resolved"], len(missing))
        self.assertEqual(after["summary"]["checks"], len(TYPES))
        for report in (before, after):
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            links = references(report)
            for i in range(len(TYPES)):
                self.assertNotIn("code", links[f"net{i}"])
                self.assertEqual("surcharge" in links[f"net{i}"], report is after)
            for kind in ("json", "text", "html", "markdown", "sarif"):
                self.assertNotIn("_accountMemo", render(report, kind))

    def test_source(self):
        self.verify(lambda text, prior: assess({"Sales.lean": text}, baseline=prior))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)
