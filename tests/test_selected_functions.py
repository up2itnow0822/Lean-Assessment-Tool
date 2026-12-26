"""A selected method must keep its argument roles in both a type and a body."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.render import render
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

FORMS = (
    "cap",
    "(cap)",
    "id cap",
    "(id cap)",
    "(@id _ cap)",
    "(id (a := cap))",
    "((cap : True → Nat → Nat))",
    "(show True → Nat → Nat from cap)",
    "(show True → Nat → Nat by exact cap)",
    "(by exact cap : True → Nat → Nat)",
    "(if b then cap else extra)",
    "(bif b then cap else extra)",
    "(match b with | true => cap | false => extra)",
    "(if (decide (1=1)) then id cap else id extra)",
    "(if b then (cap : True → Nat → Nat) else extra)",
    "(if b then cap else extra : True → Nat → Nat)",
    "(let f := cap; f)",
    "(let f := if b then cap else extra; f)",
    "(let f := id cap; f)",
    "(let f : True → Nat → Nat := cap; f)",
    "(cap,extra).1",
    "(extra,cap).2",
    "(cap,extra).fst",
    "(extra,cap).snd",
    "(if b then (cap,extra) else (extra,cap)).1",
    "((cap, extra).1)",
    "((cap,extra).fst)",
    "(Prod.fst (cap, extra))",
    "Prod.fst (cap, extra)",
    "(Prod.snd (extra, cap))",
    "Prod.snd (extra, cap)",
    "(let pair := (cap,extra); pair.1)",
    "(let (f, _) := (cap,extra); f)",
    "(fun h n => cap h n)",
    "(fun (h : True) (n : Nat) => cap h n)",
    "(fun h => cap h)",
    "(fun h => fun n => cap h n)",
    "(fun h n => cap (n := n) h)",
    "((fun f => f) cap)",
    "((fun (f : True → Nat → Nat) => f) cap)",
    "(cap · ·)",
    "(if b then (cap · ·) else (extra · ·))",
    "((if b then cap else extra) · ·)",
    "(let f := (cap · ·); f)",
    "((id (if b then cap else extra)))",
    "((some cap).getD extra)",
    "((some cap |>.getD extra))",
    "(Option.getD (some cap) extra)",
    "((some cap).getD cap : True → Nat → Nat)",
    "([cap].headD extra)",
    "([cap,extra].getD 0 extra)",
    "(#[cap,extra].getD 0 extra)",
    "(List.headD [cap] extra)",
    "(match some cap with | some f => f | none => extra)",
    "(match (cap,extra) with | (f, _) => f)",
    "(if let some f := some cap then f else extra)",
    "(if b then (let f := cap; f) else (let g := extra; g))",
    "(if b then (cap,extra).1 else (extra,cap).1)",
    "(if b then (fun h n => cap h n) else (fun h n => extra h n))",
    "(show _ from cap)",
    "(cap |> id)",
    "(id <| cap)",
    "(id $ cap)",
    "(match some extra with | none => extra | some _ => cap)",
)


def arguments(fee, proof, reverse):
    return f"({fee} : Nat) ({proof} : True)" if reverse else f"({proof} : True) ({fee} : Nat)"


def functions(reverse, *, repair=False, private=True):
    lines = [
        "def stamp := 3",
        f"def cap {arguments('n', '_receipt', reverse)} := n + 1",
        f"def extra {arguments('m', '_h', reverse)} := m + 2",
    ]
    evidence = "(let _concealed := stamp; .intro)" if private else "True.intro"
    value = "3" if repair else "sorry"
    args = f"{value} {evidence}" if reverse else f"{evidence} {value}"
    for i, original in enumerate(FORMS):
        f = original
        if reverse:
            f = f.replace("True → Nat → Nat", "Nat → True → Nat")
            f = f.replace(
                "fun (h : True) (n : Nat) => cap h n", "fun (n : Nat) (h : True) => cap n h"
            )
            f = f.replace("fun h n => cap (n := n) h", "fun n h => cap (n := n) h")
        for index, saved in product((True, False), repeat=2):
            prefix = ("bound" if index else "body") + ("Local" if saved else "Direct")
            name = f"{prefix}{i}"
            call = f"let f := {f}; f {args}" if saved else f"{f} {args}"
            clause = f"(i : Fin ({call})) := i.val" if index else f": Nat := {call}"
            lines.append(f"def {name} (b : Bool) {clause}")
    return "\n".join(lines) + "\n"


def sites(text):
    return [
        (i, row.index("sorry") + 1) for i, row in enumerate(text.splitlines(), 1) if "sorry" in row
    ]


class SelectedFunctions(unittest.TestCase):
    def check(self, read):
        for reverse in (False, True):
            text = functions(reverse)
            report = read(text)
            expected = sites(text)
            self.assertEqual(len(expected), 256)
            self.assertEqual(locations(report), expected)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"]["units"], 259)
            self.assertNotIn("_concealed", render(report, "json"))
            self.assertEqual([k for k, v in references(report).items() if "stamp" in v], [])

    def test_proof_edits_and_repairs(self):
        for reverse in (False, True):
            original = assess({"Readings.lean": functions(reverse)})
            changed = assess(
                {"Readings.lean": functions(reverse, private=False)}, baseline=original
            )
            fixed = assess({"Readings.lean": functions(reverse, repair=True)}, baseline=original)
            self.assertEqual(changed["score"], original["score"])
            self.assertEqual(references(changed), references(original))
            self.assertEqual(locations(changed), sites(functions(reverse, private=False)))
            self.assertEqual(locations(fixed), [])
            self.assertEqual(fixed["comparison"]["resolved"], 256)
            for kind in ("json", "html", "text", "markdown", "sarif"):
                for report in (original, fixed):
                    self.assertNotIn("_concealed", render(report, kind))

    def test_source(self):
        self.check(lambda text: assess({"Readings.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_repaired_functions_remain_visible(self):
        for reverse in (False, True):
            text = functions(reverse, repair=True)
            clean = evaluate(text)
            self.assertEqual(locations(clean), [])
            self.assertEqual(clean["summary"]["uncertain_regions"], 0)
            links = references(clean)
            self.assertEqual(links, references(assess({"Readings.lean": text})))
            self.assertEqual(sum(len(values) for values in links.values()), 404)
            self.assertNotIn("_concealed", render(clean, "json"))
