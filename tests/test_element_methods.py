"""Exercise the method of a callback parameter through shadowing and saved names."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_returned_methods import INVENTORY, PROOF, VALUE
from tests.test_signature_order import locations, references

STOCK = (
    INVENTORY
    + """def deals : List Cash := [change]
def prices : Array Cash := #[change]
def members : Vector Cash 1 := #v[change]
def active : Option Cash := some change

structure Lot where
  base : Nat
  ready : True
def Lot.fee (x : Lot) (miles : Nat) (_ok : True) := x.base + miles
def wheel : Lot := ⟨3,True.intro⟩
def bins : List Lot := [wheel]
def stock : Array Lot := #[wheel]
def goods : Vector Lot 1 := #v[wheel]
def sale : Option Lot := some wheel
def weights : List Nat := [3]
def parts : Array Nat := #[3]
def widths : Vector Nat 1 := #v[3]
def quoteValue : Option Nat := some 3
"""
)
FORMAT = {"List": "[{}]", "Array": "#[{}]", "Vector": "#v[{}]", "Option": "some {}"}
CHARGE = {"Meter": 6, "Cash": 106, "Nat": 8, "Lot": 8}
METHODS = {k + ".fee" for k in CHARGE}


def variations(xs, collection, owner):
    other = "Cash" if owner == "Meter" else "Meter"
    for body in (
        "x.fee ARG",
        "(x).fee ARG",
        "let y := x; y.fee ARG",
        "let x := x; x.fee ARG",
        "(fun y => x.fee ARG) 1",
    ):
        yield owner, f"{xs}.map (fun x => {body})"
    yield owner, f"{collection}.map (fun x => x.fee ARG) {xs}"
    yield owner, f"{xs} |>.map fun x => x.fee ARG"
    yield owner, f"{xs}.map (fun x => x.fee ARG) |>.map id"
    yield other, f"{xs}.map (α := {other}) (fun x => x.fee ARG)"
    yield other, f"{xs}.map (fun (x : {other}) => x.fee ARG)"
    yield other, f"{xs}.map (fun x => let x : {other} := x; x.fee ARG)"
    yield "Nat", f"{xs}.map (fun x => (x 2).fee ARG)"


def values():
    for owner, groups in (
        ("Lot", ("bins", "stock", "goods", "sale")),
        ("Nat", ("weights", "parts", "widths", "quoteValue")),
    ):
        for xs, kind in zip(groups, FORMAT, strict=True):
            expected = FORMAT[kind].format(CHARGE[owner])
            for initial in (xs, f"({xs}.map id)", f"({xs}.map (fun x => x))"):
                yield f"{initial}.map (fun x => x.fee ARG)", owner, expected, False
            yield f"{xs}.all (fun x => x.fee ARG == 8)", owner, "true", False
            if kind != "Option":
                yield f"{xs}.reverse.map (fun x => x.fee ARG)", owner, expected, False
                yield f"{xs}.foldl (fun n x => n+x.fee ARG) 0", owner, 8, False
                yield f"{xs}.foldr (fun x n => n+x.fee ARG) 0", owner, 8, False


def methods():
    yield from values()
    for label, groups in (
        ("Meter", ("meters", "entries", "unitCosts", "credit")),
        ("Cash", ("deals", "prices", "members", "active")),
    ):
        for xs, kind in zip(groups, FORMAT, strict=True):
            for owner, expr in variations(xs, kind, label):
                yield expr, owner, FORMAT[kind].format(CHARGE[owner]), False
    for expr in (
        "meters.head!.toCash",
        "(meters.head!).toCash",
        "entries.back.toCash",
        "unitCosts.head.toCash",
        "credit.get!.toCash",
        "meters.reverse.head!.toCash",
        "(meters.map (fun x => x.toCash)).headD change",
    ):
        yield f"({expr}).fee ARG", "Cash", 106, True
        yield f"({expr} 2).fee ARG", "Nat", 8, True


def charges(value, proof):
    lines: list[str] = [*STOCK.splitlines()]
    sites = []
    links = {}
    for i, (template, owner, answer, changed) in enumerate(methods()):
        name = f"cost{i}"
        args = (proof, value) if owner == "Meter" else (value, proof)
        term = template.replace("ARG", " ".join(args))
        lines.append(f"def {name} := {term}")
        links[name] = {owner + ".fee"} | ({"Meter.toCash"} if changed else set())
        if value != "5":
            needle = "sorry" if value == VALUE else "IO.Process.output"
            sites.append((len(lines), lines[-1].index(value) + value.index(needle) + 1))
        if value != VALUE:
            lines.append(f"#guard {name} == {answer}")
    return "\n".join(lines) + "\n", sites, links


class ElementMethods(unittest.TestCase):
    def verify(self, read):
        draft, sites, links = charges(VALUE, PROOF)
        dirty = read(draft)
        self.assertEqual(locations(dirty), sites)
        self.assertFalse(gate(dirty, fail_on="error")["passed"])
        clean = read(charges("5", "True.intro")[0], baseline=dirty)
        self.assertEqual(locations(clean), [])
        self.assertEqual(clean["summary"]["checks"], len(links))
        self.assertTrue(gate(clean, fail_on="error")["passed"])
        self.assertEqual(
            sum(f["rule"] == "COR001" for f in clean["comparison"]["resolved_findings"]), len(sites)
        )
        private = read(charges("5", "(let _ticket := IO.Process.output; True.intro)")[0])
        self.assertEqual(private["score"]["dimensions"], clean["score"]["dimensions"])
        self.assertEqual(references(private), references(clean))
        payload, expected, _ = charges("(let _entry := IO.Process.output; 5)", "True.intro")
        data = read(payload)
        self.assertEqual(locations(data), [])
        self.assertEqual(
            [(f["line"], f["column"]) for f in data["findings"] if f["rule"] == "SEC004"], expected
        )
        self.assertFalse(gate(data, thresholds={"security": 100})["passed"])
        for report in (clean, dirty, private, data):
            self.check_links(report, links)

    def check_links(self, report, links):
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        found = references(report)
        for name, expected in links.items():
            self.assertEqual(
                set(found[name]) & (METHODS | {"Meter.toCash", "badge"}), expected, name
            )
        for fmt in ("text", "markdown", "sarif", "json", "html"):
            self.assertNotIn("_ticket", render(report, fmt))

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.verify(evaluate)
