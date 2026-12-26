"""Exercise lookup and accumulator roles on named, literal and grouped receivers."""

import re
import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.model import Source
from lean_assess.render import render
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

SYNTAX = """def List.shipLabel (_xs : List Nat) : Nat := 4
def Array.parcelLabel (_xs : Array Nat) : Nat := 9
def opening := [1, 2].shipLabel
def stock := #[3, 4].parcelLabel
def nested := ([2, 1]).shipLabel
structure Pack where
  label : Nat
def Pack.shipLabel (p : Pack) : Nat := p.label
def byIndex (xs : Vector Pack 1) := xs[0].shipLabel
section
  local syntax (name := sku) "[" term,* "]" : term
  def mixed := [1, 2].shipLabel
  def wrapped := ([2, 1]).shipLabel
  def stored := #[3, 4].parcelLabel
end
def closing := [1, 2].shipLabel
"""


def calls(owner, method, item):
    f = "(fun a b => a + b)"
    name = f"{owner}.{method}"
    target = f"{item}.{method}"
    step = f"{target} {f}"
    return (
        f"{step} sorry",
        f"({step}) sorry",
        f"(let f := {step}; f sorry)",
        f"{item} |>.{method} {f} sorry",
        f"{target} (init := sorry) {f}",
        f"{step} (init := sorry)",
        f"({target}) {f} sorry",
        f"{name} {f} sorry {item}",
        f"{name} (init := sorry) {f} {item}",
        f"(let f := {name} {f}; f sorry {item})",
        f"{step} <| sorry",
        f"{step} (by exact sorry)",
        f"{step} (sorry : Nat)",
        f"{step} (show Nat from sorry)",
        f"{step} (cap (let _receipt := stamp; .intro) sorry)",
        f"{step} (cap (by have _receipt := stamp; trivial) sorry)",
    )


def folds(bound):
    output = ["def stamp := 7", "def cap (_h : True) (amount : Nat) : Nat := amount + 2"]
    for owner, method in product(("List", "Array"), ("foldl", "foldr")):
        data = "[2, 3]" if owner == "List" else "#[2, 3]"
        typ = f"{owner} Nat"
        for item in ("xs", f"({data} : {typ})", data):
            for expr in calls(owner, method, item):
                result = f"(n : Fin ({expr})) := n.val + sorry" if bound else f": Nat := {expr}"
                output.append(f"def fold{len(output) - 1} (xs : {typ}) {result}")
    return "\n".join(output) + "\n"


class FoldArguments(unittest.TestCase):
    def check(self, read):
        for bound in (True, False):
            text = folds(bound)
            src = Source("Readings.lean", text)
            sites = [src.at(m.start()) for m in re.finditer("sorry", text)]
            self.assertEqual(len(sites), 384 if bound else 192)
            report = read(text)
            self.assertEqual(locations(report), sites)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertFalse(any("stamp" in links for links in references(report).values()))
            for fmt in ("json", "markdown", "html", "sarif", "text"):
                self.assertNotIn("_receipt", render(report, fmt))

    def test_source(self):
        self.check(lambda text: assess({"Readings.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check(evaluate)

    def test_syntax_changes_only_the_visible_literal(self):
        links = references(assess({"Readings.lean": SYNTAX}))
        for key in ("opening", "nested", "closing"):
            self.assertEqual(links[key], ["List.shipLabel"])
        for key in ("stock", "stored"):
            self.assertEqual(links[key], ["Array.parcelLabel"])
        for key in ("mixed", "wrapped", "byIndex"):
            self.assertNotIn("List.shipLabel", links[key])
        array = SYNTAX.replace('"["', '"#["')
        changed = references(assess({"Readings.lean": array}))
        self.assertEqual(changed["mixed"], ["List.shipLabel"])
        self.assertEqual(changed["stored"], [])

    def test_imported_bracket_syntax(self):
        prefix = """import Supply
def List.hours (_xs : List Nat) : Nat := 4
def Array.cost (_xs : Array Nat) : Nat := 8
def sample := [1, 2].hours
def bill := #[1, 2].cost
"""
        rule = 'syntax "[" term,* "]" : term'
        scoped = f"namespace Depot\nscoped {rule}\nend Depot"
        forms = [
            ("local " + rule, True, True),
            ('notation xs "[" step "]" ys => step xs ys', True, True),
            ('notation:68 x:69 "#[" i "]" => x i', True, True),
            ('notation:68 (name := batch) "[" a "," b "]" => Prod.mk a b', False, True),
            ('syntax:arg (name := next) (priority := high) "#[" term,* "]" : term', True, False),
            ('syntax "[" term,* "]" : tactic', True, True),
            ('syntax term:arg "[" term "]" : term', True, True),
            ('syntax ("[" term,* "]") : term', False, True),
            ('macro tag:"[" xs:term,* "]" : term => `(true)', False, True),
            ('macro "[" xs:term,* "]" : tactic => `(tactic| skip)', True, True),
            ('elab "#[" xs:term,* "]" : term => pure (Lean.mkNatLit 1)', True, False),
            (rule, False, True),
            (rule.replace('"["', '"#["'), True, False),
            ('macro "[" xs:term,* "]" : term => `(true)', False, True),
            (scoped, True, True),
        ]
        for custom, use_list, use_array in forms:
            text = prefix
            if custom == scoped:
                text += "open scoped Depot\ndef after := [1, 2].hours\n"
            report = assess({"Supply.lean": custom + "\n", "Stock.lean": text})
            file = next(f for f in report["files"] if f["path"] == "Stock.lean")
            links = {d["name"]: d["references"] for d in file["declarations"]}
            self.assertEqual(links["sample"], ["List.hours"] if use_list else [], custom)
            self.assertEqual(links["bill"], ["Array.cost"] if use_array else [], custom)
            if custom == scoped:
                self.assertEqual(links["after"], [])
