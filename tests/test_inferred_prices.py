"""Grouped parameters and powers can change the arity of a saved price."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

# Value when the promotion is active, followed by the result at run time.
# Each row is paired with #guard calls in both branches after replacing the hole.
OPEN = [
    ("((fun (x) => x) 7)", 7),
    ("((fun (x : _) => x) 7)", 7),
    ("((fun (x y : _) => y) (y := 7) (7 : Nat))", 7),
    ("((fun (x y) => x + y) (6 : Nat) (1 : Nat))", 7),
    ("(let f (x : _) := x; f 7)", 7),
    ("(2 ^ (3 : Nat))", 8),
    ("(2 ^ (3 : Nat) + 1)", 9),
    ("(7 &&& 5)", 5),
    ("(7 ||| 2)", 7),
    ("(7 ^^^ 1)", 6),
    ("(Id.run do return 7)", 7),
    ("(OfNat.ofNat 7)", 7),
    ("(7 |>.add 2)", 9),
    ("(show _ from 7)", 7),
    ("(match true with | _ => (7 : Nat))", 7),
]
FIXED = [
    ("((fun (x : Nat) => x) 7)", 7),
    ("((fun (x y : Nat) => x + y) 6 1)", 7),
    ("(let f (x : Nat) := x; f 7)", 7),
    ("((2 : Nat) ^ 3)", 8),
    ("(7 <<< 1)", 14),
    ("(7 >>> 1)", 3),
    ("(Id.run (pure (7 : Nat)))", 7),
    ("((7 : Nat).add 2)", 9),
    ("(show Nat from 7)", 7),
]
NOTE = "(by let _verification := auditLog; exact True.intro)"
FEE = "(by exact sorry)"


def invoices():
    lines = ["set_option linter.unusedVariables false", "def auditLog := 18"]
    sites = []
    for i, (term, value) in enumerate(OPEN + FIXED):
        # In a fixed expression the default rate follows the still-abstract
        # base. The proof must hold independently of the eventual base.
        condition = "promo" if i < len(OPEN) else "True"
        offer = f"if {condition} then {term} else"
        proof = f"(by cases promo <;> rfl : ({offer} {value}) = {value})"
        lines.extend(
            [
                f"def order{i} (promo : Bool) (base : Nat) (rate : Nat := base)",
                f"    (ok : ({offer} rate) = {value}) (paid : True) (extra : Nat) := base + rate + extra",
                f"def total{i} (promo : Bool) : Nat :=",
                f"  let finish := order{i} promo (ok := {proof})",
            ]
        )
        call = f"  finish {NOTE} {FEE}" if i < len(OPEN) else f"  finish {FEE} {NOTE} 4"
        sites.append((len(lines) + 1, call.index("sorry") + 1))
        lines.append(call)
    return "\n".join(lines) + "\n", sites


def settled(text):
    lines = [text.replace(FEE, "4").rstrip()]
    for i, (_, value) in enumerate(OPEN + FIXED):
        total = 2 * value + 4 if i < len(OPEN) else 12
        for promo in ("true", "false"):
            lines.append(f"#guard total{i} {promo} == {total}")
    return "\n".join(lines) + "\n"


def source(text, baseline=None):
    return assess({"Payment.lean": text}, Policy(dependencies=1), baseline)


class InferredPrices(unittest.TestCase):
    def inspect(self, reader):
        text, sites = invoices()
        pending = reader(text)
        self.assertEqual(locations(pending), sites)
        self.assertFalse(gate(pending, fail_on="error")["passed"])
        clear = reader(settled(text), pending)
        self.assertEqual(locations(clear), [])
        self.assertEqual(clear["summary"]["checks"], 2 * len(sites))
        self.assertEqual(clear["comparison"]["resolved"], len(sites))
        for report in (pending, clear):
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertFalse(report["summary"].get("unconfirmed_checks"))
            refs = references(report)
            for i in range(len(sites)):
                self.assertEqual(refs[f"total{i}"], [f"order{i}"])
            for kind in ("text", "json", "markdown", "html", "sarif"):
                self.assertNotIn("_verification", render(report, kind))

    def test_source(self):
        self.inspect(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.inspect(evaluate)

    def test_score_and_proof_only_edits(self):
        # Measure a single order so that file-size and group-count limits
        # stay at their defaults and only a new edge can fail the gate.
        text = "\n".join(settled(invoices()[0]).splitlines()[:7]) + "\n"
        previous = source(text.replace(NOTE, "True.intro"))
        for note in (NOTE, NOTE.replace("True.intro", "sorry")):
            report = source(text.replace(NOTE, note), previous)
            self.assertEqual(locations(report), [])
            self.assertEqual(previous["score"], report["score"])
            self.assertEqual(report["comparison"]["new"], 0)
            self.assertTrue(gate(report, thresholds={"cohesion": 100})["passed"])
