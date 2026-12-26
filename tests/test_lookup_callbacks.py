"""A lookup returns a function whose next argument may be proof or program data."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

# Each row names both the lookup expression and the parameter it needs.
# F is replaced with the actual type in the two different argument orders.
LOOKUPS = (
    ("(some air).getD road", ""),
    ("(some air) |>.getD road", ""),
    ("(some air).getD (dflt := road)", ""),
    ("Option.getD (some air) road", ""),
    ("opt.getD road", "(opt : Option F)"),
    ("[air].headD road", ""),
    ("[air].getD 0 road", ""),
    ("[air].getLastD road", ""),
    ("List.headD [air] road", ""),
    ("List.getD [air] 0 road", ""),
    ("xs.getD 0 road", "(xs : List F)"),
    ("#[air].getD 0 road", ""),
    ("Array.getD #[air] 0 road", ""),
    ("a.getD 0 road", "(a : Array F)"),
    ("[air].head (by decide)", ""),
    ("List.head [air] (by decide)", ""),
    ("[air].getLast (by decide)", ""),
    ("(some air).get (by decide)", ""),
    ("xs.head h", "(xs : List F) (h : xs ≠ [])"),
    ("List.head xs h", "(xs : List F) (h : xs ≠ [])"),
    ("Bool.rec (motive := fun _ => F) air road true", ""),
    ("Bool.casesOn (motive := fun _ => F) true air road", ""),
    ("Nat.rec (motive := fun _ => F) air (fun _ _ => road) 1", ""),
    ("List.rec (motive := fun _ => F) air (fun _ _ _ => road) [3]", ""),
)


def declaration(name, selection, base, form, values, bound):
    lookup, params = selection
    receiver = lookup.replace("F", f"({base})")
    head = (receiver, f"({receiver})", f"let f := {receiver}; f")[form]
    selected = f"{head} {values}"
    result = f"(i : Fin ({selected})) := i.val" if bound else f": Nat := {selected}"
    start = "noncomputable " if "motive" in lookup and not bound else ""
    return f"{start}def {name} {params.replace('F', f'({base})')} {result}"


def routes(reverse=False, *, hidden=True, repair=False):
    base = "Nat → True → Nat" if reverse else "True → Nat → Nat"
    approval = "(let _approval := internal; sorry)" if hidden else "True.intro"
    price = "4" if repair else "sorry"
    values = f"{price} {approval}" if reverse else f"{approval} {price}"
    signature = "(n : Nat) (_p : True)" if reverse else "(_p : True) (n : Nat)"
    rows = [
        "def internal : Nat := 9",
        f"def air {signature} : Nat := n + 1",
        f"def road {signature} : Nat := n + 3",
    ]
    links = {"internal": [], "air": [], "road": []}
    sites = []
    for selection, form, bound in product(LOOKUPS, range(3), (False, True)):
        name = f"route{len(rows)}"
        links[name] = [label for label in ("air", "road") if label in selection[0]]
        rows.append(declaration(name, selection, base, form, values, bound))
        if not repair:
            column = rows[-1].index(price) if reverse else rows[-1].rindex(price)
            sites.append((len(rows), column + 1))
    return "\n".join(rows) + "\n", sites, links


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


class LookupCallbacks(unittest.TestCase):
    def check(self, reader):
        for reverse in (False, True):
            text, sites, links = routes(reverse)
            self.assertEqual(len(sites), 144)
            report = reader(text)
            self.assertEqual(locations(report), sites)
            self.assertEqual(references(report), links)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            for fmt in ("json", "html", "markdown", "text", "sarif"):
                self.assertNotIn("_approval", render(report, fmt))
            repaired, _, _ = routes(reverse, repair=True)
            fixed = reader(repaired, baseline=report)
            self.assertEqual(locations(fixed), [])
            self.assertEqual(references(fixed), links)
            cleared = fixed["comparison"]["resolved_findings"]
            self.assertEqual(sum(f["rule"] == "COR001" for f in cleared), len(sites))
            self.assertEqual(fixed["score"]["dimensions"]["correctness"], 100)

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check(evaluate)

    def test_proof_only_edit(self):
        for reverse in (False, True):
            original = source(routes(reverse, hidden=False)[0])
            changed = source(routes(reverse)[0], baseline=original)
            self.assertEqual(changed["score"], original["score"])
            self.assertEqual(references(changed), references(original))
            self.assertEqual(
                {f["state"] for f in changed["findings"] if f["rule"] == "COR001"}, {"retained"}
            )
            self.assertTrue(gate(changed, fail_on="error")["passed"])
