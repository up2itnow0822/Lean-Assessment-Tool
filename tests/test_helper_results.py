"""Shadowing must preserve program errors and exclude genuine helper proofs."""

import itertools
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


CALLBACKS = """\
def daily := 12
def model (p : Prop) (run : (p : Type) → p → Nat) : Nat := daily + run Nat (by sorry)
def witnessFn (p : Type) (run : (p : Prop) → p → Nat) : Nat := daily + run True (by sorry)
def model2 (p : Prop) (run : (p : Type) → p) : Nat := daily + run Nat
def witnessFn2 (p : Type) (run : (p : Prop) → p) : Nat := let _ok := run True; daily
def dataFn (p : Prop) (run : (p : Type) → p → p) : Nat := run Nat (daily + (sorry : Nat))
def certFn (p : Type) (run : (p : Prop) → p → p) : Nat := let _ok := run True (by sorry); daily
def modelLet (p : Prop) : Nat := let run : (p : Type) → p → Nat := fun _ _ => daily; run Nat (by sorry)
def witnessLet (p : Type) : Nat := let run : (p : Prop) → p → Nat := fun _ _ => daily; run True (by sorry)
def callbackForm (p : Prop) : Nat := let run (f : (p : Type) → p → Nat) : Nat := f Nat (by sorry); run (fun _ _ => daily)
def callbackCert (p : Type) : Nat := let run (f : (p : Prop) → p → Nat) : Nat := f True (by sorry); run (fun _ _ => daily)
def callbackLoc (p : Prop) : Nat := run (fun _ _ => daily) where
  run (f : (p : Type) → p → Nat) : Nat := f Nat (by sorry)
def callbackLocProof (p : Type) : Nat := run (fun _ _ => daily) where
  run (f : (p : Prop) → p → Nat) : Nat := f True (by sorry)
"""


def dependent_case(i, layout, name, hole, parameter, numerical):
    outer, inner, arg = ("Prop", "Type", "Nat") if numerical else ("Type", "Prop", "True")
    signature = f"rate ({name} : {inner})"
    target = f"rate {arg}"
    if parameter:
        helper = signature + (" (x : p) : p := x" if numerical else " (_x : p) : Nat := daily")
        target += f" ({hole})"
    else:
        body = f"({hole})" if hole.startswith("by") and layout != "where" else hole
        helper = f"{signature} : p := {body}"
        if not numerical:
            target = f"let _ok := {target}; daily"
    if numerical:
        target = "daily + " + target
    header = f"def {'bill' if numerical else 'receipt'}{i} (p : {outer}) : Nat := "
    formula = f"{target} where\n  {helper}" if layout == "where" else f"{layout} {helper}; {target}"
    return header + formula


def dependent_helpers():
    """Give each pair the same binder spelling and opposite sorts."""
    lines = ["def daily := 6"]
    data, proof = [], []
    forms = itertools.product(
        ("where", "let", "let rec"), ("p", "«p»"), ("sorry", "by exact sorry"), (True, False)
    )
    for i, (layout, name, hole, parameter) in enumerate(forms):
        for numerical in (True, False):
            case = dependent_case(i, layout, name, hole, parameter, numerical).splitlines()
            first = len(lines) + 1
            lines.extend(case)
            points = data if numerical else proof
            points.extend(
                (j, line.index("sorry") + 1)
                for j, line in enumerate(case, first)
                if "sorry" in line
            )
    return "\n".join(lines) + "\n", data, proof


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

        self.verify_inputs(reader)

    def verify_inputs(self, reader):
        report = reader(CALLBACKS)
        file = report["files"][0]
        self.assertEqual(errors(report), [(2, 80), (6, 77), (8, 98), (10, 92), (13, 53)])
        self.assertEqual(file["proof_ranges"], [])
        self.assertEqual([u["references"] for u in file["declarations"][1:]], [["daily"]] * 12)
        self.assertEqual([a for a, *_ in file["embedded_ranges"]], [3, 5, 7, 9, 11, 15])

        text, data, proof = dependent_helpers()
        report = reader(text)
        file = report["files"][0]
        self.assertEqual(errors(report), data)
        self.assertEqual(file["proof_ranges"], [])
        self.assertEqual((len(data), len(proof)), (24, 24))
        self.assertEqual(
            [d["references"] for d in file["declarations"][1:]], [["daily"]] * (2 * len(data))
        )
        for point in proof + data:
            covered = any((a, b) <= point < (c, d) for a, b, c, d in file["embedded_ranges"])
            self.assertEqual(covered, point in proof, point)

    def test_source(self):
        self.verify(lambda src: assess({"Helpers.lean": src}))

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_trusted(self):
        self.verify(evaluate)
