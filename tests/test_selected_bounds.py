"""Inspect the function, branch test and scrutinee of a finite bound independently."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


BOUNDS = """def stamp : Nat := 4
def cap (_pass : True) (n : Nat) : Nat := n + 1
def extra (_proof : True) (k : Nat) : Nat := k + 2
def choice (b : Bool) (i : Fin ((if b then cap else extra) MARK MISSING)) := i.val + PREVIOUS
def explicitType (i : Fin ((cap : True → Nat → Nat) MARK MISSING)) := i.val + PREVIOUS
def projection (i : Fin ((cap, extra).fst MARK MISSING)) := i.val + PREVIOUS
def conditional (i : Fin (if (MISSING : Nat) = 0 then 4 else 3)) := i.val + PREVIOUS
def tested (i : Fin (if cap MARK MISSING = 0 then 4 else 3)) := i.val + PREVIOUS
def subject (i : Fin (match (MISSING : Nat) with | 0 => 4 | _ => 3)) := i.val + PREVIOUS
def matched (i : Fin (match cap MARK MISSING with | 0 => 4 | _ => 3)) := i.val + PREVIOUS
def paired (i : Fin (let (a, b) := (cap MARK MISSING, 1); a + b)) := i.val + PREVIOUS
def ordinary (i : Fin (cap MARK MISSING)) := i.val + PREVIOUS
def saved (b : Bool) (i : Fin (let f := if b then cap else extra; f MARK MISSING)) := i.val + PREVIOUS
def branch (b : Bool) (i : Fin (if b then cap MARK MISSING else 3)) := i.val + PREVIOUS
"""


CHECKS = """#guard choice true ⟨3, by decide⟩ == 3
#guard choice false ⟨4, by decide⟩ == 4
#guard explicitType ⟨3, by decide⟩ == 3
#guard projection ⟨3, by decide⟩ == 3
#guard conditional ⟨2, by decide⟩ == 2
#guard tested ⟨2, by decide⟩ == 2
#guard subject ⟨2, by decide⟩ == 2
#guard matched ⟨2, by decide⟩ == 2
#guard paired ⟨4, by decide⟩ == 4
#guard ordinary ⟨3, by decide⟩ == 3
#guard saved true ⟨3, by decide⟩ == 3
#guard saved false ⟨4, by decide⟩ == 4
#guard branch true ⟨3, by decide⟩ == 3
#guard branch false ⟨2, by decide⟩ == 2
"""


NAMED = """def stamp : Nat := 4
def cap (_pass : True) (n : Nat) : Nat := n + 1
def extra (_proof : True) (k : Nat) : Nat := k + 2
def choice (b : Bool) (i : Fin ((if b then cap else extra) (n := sorry) (_pass := let _private := stamp; .intro))) := i.val
def conditional (i : Fin (if cap True.intro (n := sorry) = 0 then 4 else 3)) := i.val
def matched (i : Fin (match cap True.intro (n := sorry) with | 0 => 4 | _ => 3)) := i.val
def paired (i : Fin (let (a, b) := (cap True.intro (n := sorry), 1); a + b)) := i.val
"""


NAMED_CHECKS = """#guard choice true ⟨3, by decide⟩ == 3
#guard choice false ⟨4, by decide⟩ == 4
#guard conditional ⟨2, by decide⟩ == 2
#guard matched ⟨2, by decide⟩ == 2
#guard paired ⟨4, by decide⟩ == 4
"""


LOOKUPS = """def localOnly := 6
def takeA (_ok : True) (qty : Nat) := qty + 2
def takeB (_pass : True) (amt : Nat) := amt + 2
def seat (b : Bool) (i : Fin ((if b then takeA else takeB) (let _privateReceipt := localOnly; .intro) sorry)) : Nat :=
  i.val + sorry
def listPos (x : List Nat) (i : Fin (x.getD 0 sorry)) : Nat :=
  i.val + sorry
def listFirst (x : List Nat) (i : Fin (x.headD sorry)) : Nat :=
  i.val + sorry
def arrayPos (x : Array Nat) (i : Fin (x.getD 0 sorry)) : Nat :=
  i.val + sorry
def optionValue (x : Option Nat) (i : Fin (x.getD sorry)) : Nat :=
  i.val + sorry
"""


FIXED = """def localOnly := 6
def takeA (_ok : True) (qty : Nat) := qty + 2
def takeB (_pass : True) (amt : Nat) := amt + 2
def seat (b : Bool) (i : Fin ((if b then takeA else takeB) (let _privateReceipt := localOnly; .intro) 3)) : Nat :=
  i.val
def listPos (x : List Nat) (i : Fin (x.getD 0 3)) : Nat :=
  i.val
def listFirst (x : List Nat) (i : Fin (x.headD 3)) : Nat :=
  i.val
def arrayPos (x : Array Nat) (i : Fin (x.getD 0 3)) : Nat :=
  i.val
def optionValue (x : Option Nat) (i : Fin (x.getD 3)) : Nat :=
  i.val
#guard seat true ⟨1, by decide⟩ == 1
#guard seat false ⟨1, by decide⟩ == 1
#guard listPos [] ⟨1, by decide⟩ == 1
#guard listFirst [] ⟨1, by decide⟩ == 1
#guard arrayPos #[] ⟨1, by decide⟩ == 1
#guard optionValue none ⟨1, by decide⟩ == 1
"""


def sites(text):
    return [
        (i, j + 1)
        for i, s in enumerate(text.splitlines(), 1)
        for j in range(len(s))
        if s.startswith("sorry", j)
    ]


def example(value, previous="sorry", proof="(let _privateReceipt := stamp; .intro)"):
    return BOUNDS.replace("MARK", proof).replace("MISSING", value).replace("PREVIOUS", previous)


class SelectedBounds(unittest.TestCase):
    def privacy(self, item):
        for links in references(item).values():
            self.assertFalse({"stamp", "localOnly"}.intersection(links))
        for fmt in ("json", "html", "text", "markdown", "sarif"):
            self.assertNotIn("_private", render(item, fmt))

    def compare(self, read, initial, updated, fixed, count, checks):
        before = read(initial)
        self.assertEqual(locations(before), sites(initial))
        changed = read(updated, baseline=before)
        self.assertEqual(locations(changed), sites(updated))
        self.assertEqual(len(locations(changed)), 2 * count)
        self.assertEqual(
            [f["state"] for f in changed["findings"] if f["rule"] == "COR001"],
            ["new", "retained"] * count,
        )
        self.assertFalse(gate(changed, fail_on="error")["passed"])
        clean = read(fixed, baseline=changed)
        self.assertGreaterEqual(clean["comparison"]["resolved"], count * 2)
        self.assertTrue(gate(clean, fail_on="error")["passed"])
        self.assertEqual(locations(clean), [])
        self.assertEqual(clean["summary"]["checks"], checks)
        for item in (before, changed, clean):
            self.privacy(item)

    def check(self, read):
        self.compare(read, example("3"), example("sorry"), example("3", "0") + CHECKS, 11, 14)
        self.compare(
            read, LOOKUPS.replace("sorry)) : Nat :=", "3)) : Nat :="), LOOKUPS, FIXED, 5, 6
        )
        faulty = read(NAMED)
        self.assertEqual(locations(faulty), [(4, 66), (5, 51), (6, 50), (7, 58)])
        self.privacy(faulty)
        clean = read(NAMED.replace("sorry", "3") + NAMED_CHECKS, baseline=faulty)
        self.assertEqual(clean["summary"]["checks"], 5)
        self.assertEqual(locations(clean), [])
        self.privacy(clean)
        plain = read(example("3", "0", "True.intro") + CHECKS)
        after = read(example("3", "0") + CHECKS, baseline=plain)
        self.assertEqual(plain["score"], after["score"])
        self.assertEqual(references(plain), references(after))
        self.privacy(after)

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)
