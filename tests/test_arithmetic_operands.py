"""Standard value operands and user-defined operators taking proofs."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

PAYMENTS = """namespace Payments
def deposit := (by exact sorry) + (1 : Nat)
def cost : Nat := (1 : Nat) + (by exact sorry)
def total : Nat := (by exact sorry) + 1
def after : Nat := 2 * (by exact sorry)
def send (n : Nat) := n + (by exact sorry)
def take (n : Nat) := (by exact sorry) - n
def last := (by exact sorry) + ((1 : Nat))
def fees := ((by exact sorry)) + (2 : Nat)
def first := ((by exact sorry) + (2 : Nat)) * 7
def unit := ((2 : Nat) + (by exact sorry)) * 7
def term : Nat := (by exact sorry) + (by exact sorry)
def valid (_paid : True) : Nat := 3
def amount := valid (by let _secretProof := 2; exact sorry) + (1 : Nat)
def remainder := (1 : Nat) + valid (by exact sorry)
def charge (_k : Nat) (_paid : True) := 4
def combine := charge 7 (by exact sorry) * 3
def inner : Nat := (by have h : True := (by exact sorry); exact sorry) + (1 : Nat)
def marker := (by exact 3) + (1 : Nat)
def verified := (1 : Nat) + (by exact 3)
#guard marker == 4
#guard verified == 4
#guard amount == 4
end Payments
"""

POSITIONS = [
    (2, 26),
    (3, 41),
    (4, 30),
    (5, 34),
    (6, 37),
    (7, 33),
    (8, 23),
    (9, 24),
    (10, 25),
    (11, 36),
    (12, 29),
    (12, 48),
    (18, 65),
]
SYNTAX = (
    'infixl:65 (priority := high) " + " => check',
    'notation:65 (priority := high) x:66 " + " y:65 => check x y',
    'macro:65 (priority := high) x:term:66 " + " y:term:65 : term => `(check $x $y)',
    "macro_rules | `($x + $y) => `(check $x $y)",
    'syntax:65 (priority := high) term:66 " + " term:65 : term\n'
    "local macro_rules | `($x + $y) => `(check $x $y)",
)
LOCAL = """namespace Records
def check (_ : True) (n : Nat) := n

section
local {grammar}

def monthly := (by let _evidence := 8; exact sorry) + (3 : Nat)
#guard monthly == 3
end

def fees := (by exact sorry) + (3 : Nat)
end Records
"""
CONSUMER = """import Prices
def monthly := (by let _evidence := 8; exact sorry) + (3 : Nat)
#guard monthly == 3
"""


def scan(text):
    return assess({"Amounts.lean": text})


def both_sides():
    for i, op in enumerate("+-*/%^"):
        yield f"def initial{i} (n : Nat) : Nat := (by exact sorry) {op} n"
        yield f"def ending{i} (n : Nat) : Nat := n {op} (by exact sorry)"


class ArithmeticOperands(unittest.TestCase):
    def check_private(self, report, name):
        for kind in ("json", "html", "text", "markdown", "sarif"):
            self.assertNotIn(name, render(report, kind))

    def check_values(self, reader):
        report = reader(PAYMENTS)
        self.assertEqual(locations(report), POSITIONS)
        self.assertEqual(report["summary"]["checks"], 3)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(references(report)["Payments.combine"], ["Payments.charge"])
        self.check_private(report, "_secretProof")

        report = reader("\n".join(both_sides()) + "\n")
        self.assertEqual(locations(report), [(i, 43 if i % 2 else 46) for i in range(1, 13)])
        self.assertEqual(report["summary"]["uncertain_regions"], 0)

    def check_local(self, reader, grammar):
        report = reader(LOCAL.format(grammar=grammar))
        self.assertEqual(locations(report), [(11 + grammar.count("\n"), 23)])
        self.assertEqual(report["summary"]["checks"], 1)
        self.assertEqual(report["summary"]["uncertain_regions"], int(reader is scan))
        self.check_private(report, "_evidence")

    def test_source(self):
        self.check_values(scan)
        for grammar in SYNTAX:
            with self.subTest(grammar=grammar):
                self.check_local(scan, grammar)

    def test_imported_grammar(self):
        for grammar in SYNTAX:
            header = "module\npublic def check (_ : True) (n : Nat) := n\n"
            module = header + grammar.replace("local ", "") + "\n"
            with self.subTest(grammar=grammar):
                report = assess({"Prices.lean": module, "Consumer.lean": CONSUMER})
                self.assertEqual(locations(report), [])
                self.assertEqual(report["summary"]["uncertain_regions"], 1)
                self.check_private(report, "_evidence")

    def test_local_grammar_does_not_escape_module(self):
        header = "module\npublic def check (_ : True) (n : Nat) := n\n"
        module = header + "local " + SYNTAX[2] + "\n"
        client = "import Prices\ndef fees := (by exact sorry) + (3 : Nat)\n"
        report = assess({"Prices.lean": module, "Consumer.lean": client})
        self.assertEqual(locations(report), [(2, 23)])
        self.assertEqual(report["summary"]["uncertain_regions"], 0)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_values(evaluate)
        self.check_local(evaluate, SYNTAX[2])
