"""Roles at the point of use for callbacks, tactic expressions and pipelines."""

import shutil
import unittest
from itertools import product

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

OPERATIONS = (
    "[rate].foldl (fun a f => a + f X) 3",
    "[rate].foldr (fun f a => f X + a) 4",
    "let fs := [rate]; fs |>.foldr (fun f a => f X + a) 4",
    "let fs := #[rate]; (fs |>.map (fun f => f X)).size",
    "let fs := some rate; (fs |>.map (fun f => f X)).getD 0",
    "let fs := [rate]; ((fs).map (fun f => f X)).sum",
    "let methods := [rate]; methods.foldl (fun a f => a + f X) 0",
    "[rate].foldl (fun a (f : True → Nat → Nat) => a + f X) 0",
    "List.foldl (fun a f => a + f X) 3 [rate]",
    "#[rate].foldl (fun a f => a + f X) 2",
    "([rate].map (fun f => f X)).sum",
    "([rate].map fun f => f X).sum",
    "[rate].map (fun f => f X) |>.sum",
    "([rate].filter (fun f => f X > 1)).length",
    "([2,3].map (fun v => v + rate X)).length",
    "[2,3].filter (fun v => rate X > v && v != 2) |>.length",
    "([2,3].filter fun v => rate X > v).length",
)
TACTICS = (
    "focus exact X",
    "(exact X)",
    "focus (exact X)",
    "any_goals exact X",
    "all_goals (focus (exact X))",
    "with_reducible exact X",
    "try exact X",
    "solve | exact X",
    "first | exact X | exact 12",
    "refine X",
    "let fee := 1; exact (fee + X)",
)
BASE = ["def register : Nat := 3", "def rate (_p : True) (n : Nat) : Nat := n + 4"]


def operations(repair=False):
    lines = BASE.copy()
    holes = []
    args = "(let _privateNote := register; sorry) " + ("6" if repair else "sorry")
    for form, bound in product(OPERATIONS, (False, True)):
        body = form.replace("X", args)
        expr = f"(i : Fin ({body})) := i.val" if bound else f": Nat := {body}"
        lines.append(f"def value{len(lines)} {expr}")
        if not repair:
            holes.append((len(lines), lines[-1].rindex("sorry") + 1))
    return "\n".join(lines) + "\n", holes


def indexes(changed=False, hidden=False):
    proof = "(let _privateNote := register; True.intro)" if hidden else "True.intro"
    amount = "sorry" if changed else "3"
    lines = BASE.copy()
    groups = {"new": [], "retained": []}
    for wrapper in TACTICS:
        body = wrapper.replace("X", f"rate {proof} {amount}")
        lines.append(f"def limit{len(lines)} (i : Fin (by {body})) := i.val + sorry")
        if changed:
            groups["new"].append((len(lines), lines[-1].index("sorry") + 1))
        groups["retained"].append((len(lines), lines[-1].rindex("sorry") + 1))
    return "\n".join(lines) + "\n", groups


def vector():
    lines = BASE.copy()
    target = []
    for name, prefix, bound in product(("head", "back"), (False, True), (False, True)):
        call = f"Vector.{name} xs" if prefix else f"xs.{name}"
        arg = f"{call} (let _privateNote := register; sorry) sorry"
        end = f"(i : Fin ({arg})) := i.val" if bound else f": Nat := {arg}"
        lines.append(f"def test{len(lines)} (xs : Vector (True → Nat → Nat) 1) {end}")
        target.append((len(lines), lines[-1].rindex("sorry") + 1))
    lines.extend(
        [
            "def first (xs : Vector (True → Nat → Nat) 1) := xs.head True.intro 8",
            "#guard first #v[rate] == 12",
        ]
    )
    return "\n".join(lines) + "\n", target


class ComputedPaths(unittest.TestCase):
    def private(self, report):
        self.assertFalse(any("register" in r for r in references(report).values()))
        for fmt in ("json", "markdown", "sarif", "text", "html"):
            self.assertNotIn("_privateNote", render(report, fmt))

    def check_reader(self, reader):
        for title, (text, sites) in (
            ("calls", operations()),
            ("fixed", operations(True)),
            ("vector", vector()),
        ):
            with self.subTest(title=title):
                report = reader(text)
                self.assertEqual(locations(report), sites)
                self.private(report)
        initial = reader(indexes()[0])
        proof = reader(indexes(hidden=True)[0], baseline=initial)
        self.private(proof)
        self.assertEqual(proof["score"], initial["score"])
        self.assertTrue(gate(proof, fail_on="error")["passed"])
        text, expected = indexes(True, True)
        trial = reader(text, baseline=initial)
        self.private(trial)
        for state, sites in expected.items():
            actual = [
                (d["line"], d["column"])
                for d in trial["findings"]
                if d["state"] == state and d["rule"] == "COR001"
            ]
            self.assertEqual(actual, sites)
        self.assertFalse(gate(trial, fail_on="error")["passed"])

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)
