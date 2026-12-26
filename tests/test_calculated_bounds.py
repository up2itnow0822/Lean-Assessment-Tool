"""Do not let the first operand absorb the next program value or a callback."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_lookup_callbacks import source
from tests.test_signature_order import locations, references

EXPRESSIONS = (
    "[1, 2].headD 0 + $",
    "[1, 2].headD 0 + charge H $",
    "(some 2).getD 0 + charge H $",
    "(some 2).getD (dflt := 3) + charge H $",
    "#[1, 2].getD 0 3 + charge H $",
    "[1, 2].foldl (· + ·) 0 + charge H $",
    "(charge H $) * [1, 2].getLastD 4",
    "if [2].headD 1 + charge H $ < 4 then 3 else 4",
    "match [2].headD 0 + charge H $ with | 0 => 3 | _ => 4",
    "if true && valid H $ then 2 else 3",
    "if false || valid H $ then 2 else 3",
    "if valid H $ && true then 2 else 3",
    "if !valid H $ then 2 else 3",
    "if !(valid H $) then 2 else 3",
    "if h : true && valid H $ then 2 else 3",
    "if True ∧ charge H $ = 1 then 2 else 3",
    "if charge H $ = 1 ∧ True then 2 else 3",
    "if False ∨ charge H $ = 1 then 2 else 3",
    "if True ∧ (charge H $ = 1) then 2 else 3",
    "if true = true ∨ charge H $ = 1 then 2 else 3",
    "if true && false || valid H $ then 2 else 3",
    "match true && valid H $ with | true => 1 | false => 2",
    "if false == valid H $ then 2 else 3",
    "if true != valid H $ then 2 else 3",
    "if ¬(charge H $ = 1) then 2 else 3",
    "if let some n := some (charge H $) then n + 1 else 3",
    "xs.foldl (fun _ _ => $) 0",
    "xs.foldr (fun a n => $ + a + n) 0",
    "xs.foldl (fun a n => charge H $ + a + n) 0",
    "xs.foldl (fun (_a _n : Nat) => charge H $) 0",
    "xs.foldl (fun _ => fun _ => charge H $) 0",
    "xs.foldl (fun _ _ => (show Nat from $)) 0",
    "[1, 2].foldl (fun _ _ => charge H $) 0",
    "List.foldl (fun _ _ => charge H $) 0 [1, 2]",
    "#[1, 2].foldr (fun _ _ => charge H $) 0",
    "Array.foldl (fun _ _ => charge H $) 0 #[1, 2]",
    "let f := fun (_a _n : Nat) => charge H $; xs.foldl f 1",
    "let f := fun (_a _n : Nat) => $; xs.foldl f 1",
)


def receipts(changed=True, private=True):
    rows = [
        "def internal : Nat := 5",
        "def charge (_ok : True) (count : Nat) := count + 1",
        "def valid (_ok : True) (count : Nat) : Bool := count > 0",
    ]
    expected = []
    links = {"internal": [], "charge": [], "valid": []}
    for index, expr in enumerate(EXPRESSIONS):
        head = f"def ticket{index} " + ("(xs : List Nat) " if "xs" in expr else "")
        proof = "(let _stamp := internal; sorry)" if private else "True.intro"
        row = f"{head}(i : Fin ({expr})) : Nat := i.val + sorry".replace("H", proof)
        if changed:
            expected.append((len(rows) + 1, row.index("$") + 1))
        row = row.replace("$", "sorry" if changed else "3")
        expected.append((len(rows) + 1, row.rindex("sorry") + 1))
        links[f"ticket{index}"] = [k for k in ("charge", "valid") if k in expr]
        rows.append(row)
    return "\n".join(rows) + "\n", expected, links


class CalculatedBounds(unittest.TestCase):
    def check(self, read):
        before, retained, _ = receipts(False, False)
        baseline = read(before)
        self.assertEqual(locations(baseline), retained)
        changed, expected, links = receipts()
        report = read(changed, baseline=baseline)
        self.assertEqual(locations(report), expected)
        self.assertEqual(references(report), links)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        labels = [f["state"] for f in report["findings"] if f["rule"] == "COR001"]
        self.assertEqual(labels, ["new", "retained"] * len(EXPRESSIONS))
        self.assertFalse(gate(report, fail_on="error")["passed"])
        for fmt in ("json", "markdown", "html", "text", "sarif"):
            self.assertNotIn("_stamp", render(report, fmt))

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check(evaluate)
