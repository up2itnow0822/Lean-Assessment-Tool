"""Shadowing must preserve program errors and exclude genuine helper proofs."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

HELPERS = ("trivial", "«trivial»", "rfl", "«rfl»", "subtotal", "«sub.total»", "receipt")
CALLS = (
    ("{name}", ""),
    ("({name})", ""),
    ("open Nat in {name}", ""),
    ("{name} 2", " (_x : Nat)"),
    ("let k := {name}; k", ""),
    ("id {name}", ""),
    ("if n == 1 then {name} else {name}", ""),
)


def helpers():
    """Produce matching proof and program variants without inspecting a report."""
    lines = ["theorem receipt : True := trivial", "def fee := 1"]
    sites = []
    names = ["fee"]
    evidence = [[1, 1]]
    for i, helper in enumerate(HELPERS):
        for j, (expr, params) in enumerate(CALLS):
            call = expr.format(name=helper)
            names.append(f"price{i}_{j}")
            lines.extend(
                [
                    f"def price{i}_{j} (n : Nat) := {call} where",
                    f"  {helper}{params} : Nat := fee + (sorry : Nat)",
                ]
            )
            sites.append((len(lines), lines[-1].index("sorry") + 1))
            lines.extend(
                [
                    f"def proof{i}_{j} (n : Nat) := {call} where",
                    f"  {helper}{params} : True := (sorry : True)",
                ]
            )
            evidence.append([len(lines) - 1, len(lines)])
    return "\n".join(lines) + "\n", sites, names, evidence


LOCALS = """def amount (h : True) := let cost (h : Nat) := h; cost (sorry : Nat)
def distinct (h : True) := let cost (v : Nat) := v; cost (sorry : Nat)
def other (h : Nat) := let cert (h : True) := h; cert True.intro
def inner (h : True) := let cost («h» : Nat) := h; cost (sorry : Nat)
def pairs (h : True) := let cost (_x h : Nat) := h; cost 1 (sorry : Nat)
def check (h : Nat) := let cert (h : True) := h; cert (by sorry)
def take (h : True) := let cost (h : Nat) := open Nat in h; cost (sorry : Nat)
def reply (h : True) := cost (sorry : Nat) where
  cost (h : Nat) := h
def applied (h : Nat) := cert True.intro where
  cert (h : True) := h
def after (h : True) := let cost (h : Nat) := h; let _ok := h; cost (sorry : Nat)
def asData (h : True) := let cost h := h; cost (sorry : Nat)
def withCaller (h : True) := let cost (h : Nat) := h; let _d := cost 0; h
"""


TRAILING = """def first := check where
  check := flag
  flag : True := True.intro
def second := check where
  flag : True := True.intro
  check := flag
def third := check where
  check := flag
  flag : Nat := sorry
def fourth := check where
  flag : Nat := sorry
  check := flag
def wrap := check where
  check := id (show True from sorry)
def wrapNum := check where
  check := id (show Nat from sorry)
def openFn (ok : True) := check where
  check := let y := ok; y
def total (cost : True) := gross (sorry : Nat) where
  gross (n : Nat) : Nat := cost n
  cost (n : Nat) : Nat := n + 1
def high (cost : True) := viaCost (sorry : Nat) where
  viaCost (cost : Nat) := cost
def quoted (trivial : True) := cost (sorry : Nat) where
  cost (trivial : Nat) := trivial
def openValue := open Nat in rate where
  rate : Nat := by exact sorry
def value (h : True) := let cost (h : Nat) := id h; cost (sorry : Nat)
def approved (h : Nat) := let valid (h : True) := id h; valid True.intro
def aliasOuter (h : Nat) := let cert (h : True) := h; let copy := cert True.intro; copy
def namedQuote (h : Nat) := let cert («h» : True) := h; cert True.intro
"""

ALIASES = """\
def certResult := let x := first; x where
  first := True.intro
def certBefore := first where
  first := let y := later; y
  later := True.intro
def certAfter := first where
  later := True.intro
  first := let y := later; y
def certId := let x := last; id x where
  first := id True.intro
  last := first
def certChain := first where
  first := let x := second; x
  second := let y := later; y
  later := True.intro
def amount := let x := total; x where
  total := let y := trivial; y
  trivial : Nat := sorry
def count := quoteValue where
  quoteValue := let y := inner; y
  inner := 4 + (sorry : Nat)
def fromParam (h : Nat) := outer True.intro where
  outer (h : True) := let proof := h; proof
def fromData (h : True) := outer (sorry : Nat) where
  outer (h : Nat) := let x := h; x
"""


def errors(report):
    return [(d["line"], d["column"]) for d in report["findings"] if d["severity"] == "error"]


class HelperResults(unittest.TestCase):
    def verify(self, reader):
        text, sites, names, evidence = helpers()
        report = reader(text)
        file = report["files"][0]
        self.assertEqual(errors(report), sites)
        self.assertEqual(file["proof_ranges"], evidence)
        self.assertEqual([d["name"] for d in file["declarations"]], names)
        self.assertEqual(
            [d["references"] for d in file["declarations"][1:]], [["fee"]] * len(sites)
        )
        report = reader(LOCALS)
        self.assertEqual(
            errors(report),
            [
                (i, line.index("sorry") + 1)
                for i, line in enumerate(LOCALS.splitlines(), 1)
                if "(sorry : Nat)" in line
            ],
        )
        self.assertEqual(report["files"][0]["proof_ranges"], [[3, 3], [6, 6], [10, 11], [14, 14]])

        report = reader(TRAILING)
        file = report["files"][0]
        self.assertEqual(
            file["proof_ranges"],
            [[1, 3], [4, 6], [13, 14], [17, 18], [29, 29], [30, 30], [31, 31]],
        )
        self.assertEqual(file["embedded_ranges"], [])
        self.assertEqual(
            errors(report),
            [(9, 17), (11, 17), (16, 30), (19, 35), (22, 36), (24, 38), (27, 26), (28, 59)],
        )
        self.assertEqual(
            [d["name"] for d in file["declarations"]],
            ["third", "fourth", "wrapNum", "total", "high", "quoted", "openValue", "value"],
        )

        report = reader(ALIASES)
        file = report["files"][0]
        self.assertEqual(
            file["proof_ranges"], [[1, 2], [3, 5], [6, 8], [9, 11], [12, 15], [22, 23]]
        )
        self.assertEqual(file["embedded_ranges"], [])
        self.assertEqual(errors(report), [(18, 20), (21, 17), (24, 35)])
        self.assertEqual([d["name"] for d in file["declarations"]], ["amount", "count", "fromData"])

    def test_source(self):
        self.verify(lambda src: assess({"Helpers.lean": src}))

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_trusted(self):
        self.verify(evaluate)
