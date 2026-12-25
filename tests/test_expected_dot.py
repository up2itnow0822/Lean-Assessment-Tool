"""A default can select a typed member even when other declarations share its name."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

SOURCE = """import Init
namespace Ticketing
@[ext]
structure Ticket where
  code : Nat
  valid : code < 20
def Ticket.blank : Ticket := ⟨8, by decide⟩
def Ticket.stamp (n : Nat) : Ticket := ⟨n % 20, Nat.mod_lt n (by decide)⟩
def blank := 33
def stamp := 32
def direct (card : Ticket := .blank) := card.code
def enclosed (card : Ticket := (.stamp 13)) := card.code
def delayed (make : Unit → Ticket := fun _ => .blank) := (make ()).code
def optional (make : Unit → Option Ticket := fun _ => pure (.stamp 17)) := make ()
def later (make : Unit → BaseIO Ticket := fun _ => pure (.blank)) := make ()
def wrapped : Option Ticket := pure (.stamp 12)
def fromInput : Nat → Option Ticket := fun n => pure (.stamp n)
def failed : Except String Ticket := pure (.blank)
def noneAtAll : Ticket := .stamp 5
def historical : Nat := blank + stamp
def reflected (t : Ticket) (_ : t.code < 20 := t.valid) := t.code
def incomplete : Ticket where
  code := sorry
  valid := sorry
def onlyProof : Ticket where
  code := 4
  valid := sorry
end Ticketing
#guard Ticketing.direct == 8
#guard Ticketing.enclosed == 13
#guard Ticketing.delayed == 8
#guard (Ticketing.optional.map (·.code)) == some 17
#guard (Ticketing.fromInput 30).map (·.code) == some 10
#guard Ticketing.historical == 65
"""

CALLS = {
    "direct": "blank",
    "enclosed": "stamp",
    "delayed": "blank",
    "optional": "stamp",
    "later": "blank",
    "wrapped": "stamp",
    "fromInput": "stamp",
    "failed": "blank",
    "noneAtAll": "stamp",
}


def refs(report):
    return {
        d["name"].removeprefix("Ticketing."): d["references"]
        for d in report["files"][0]["declarations"]
    }


class ExpectedDot(unittest.TestCase):
    def check(self, reader):
        r = reader(SOURCE)
        errors = [
            (e["line"], e["column"], e["rule"]) for e in r["findings"] if e["severity"] == "error"
        ]
        self.assertEqual(errors, [(23, 11, "COR001")])
        seen = refs(r)
        for name, target in CALLS.items():
            with self.subTest(name=name):
                self.assertEqual(seen[name], ["Ticketing.Ticket", "Ticketing.Ticket." + target])
        self.assertEqual(seen["historical"], ["Ticketing.blank", "Ticketing.stamp"])
        self.assertEqual(seen["reflected"], ["Ticketing.Ticket"])
        self.assertEqual(r["summary"]["checks"], 6)
        self.assertFalse(r["summary"].get("unconfirmed_checks"))

    def test_source(self):
        self.check(lambda text: assess({"Tickets.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_native(self):
        self.check(evaluate)

    def test_unrelated_results_and_user_defined_pure(self):
        source = (
            SOURCE
            + """open Ticketing
inductive Label where
  | blank
  | stamp (n : Nat)
def action (pure : Label → Option Ticket) : Option Ticket := pure (.blank)
def unrelated (pure : Label → Ticket) : Ticket := pure (.stamp 1)
def noInference : (Label → Option Ticket) → Option Ticket := fun pure => pure (.blank)
"""
        )
        report = refs(assess({"Client.lean": source}))
        for name in ("action", "unrelated", "noInference"):
            self.assertEqual(report[name], ["Label", "Ticketing.Ticket"])
