"""A callback reads its type where it is bound, even when a name is reused."""

import itertools
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate


def callback(layout, binder, argument, data):
    kind, type_arg = ("Type", "Nat") if data else ("Prop", "True")
    header = f"({binder} : {kind}) (read : {binder} → Nat)"
    invoke = f"read ({argument})"
    actual = f"{type_arg} (fun _ => hourly)"
    if layout == "fun":
        return f"(fun {header} => {invoke}) {actual}"
    helper = f"price {header} : Nat := {invoke}"
    if layout == "where":
        return f"price {actual} where\n  {helper}"
    return f"{layout} {helper}; price {actual}"


def examples():
    """Produce controls with a distinct name and two spellings of the same name."""
    lines = ["set_option linter.unusedVariables false", "def hourly := 4"]
    sites = []
    shapes = itertools.product(
        ("let", "let rec", "where", "fun"), ("p", "«p»", "unit"), ("sorry", "by exact sorry")
    )
    for i, (layout, binder, form) in enumerate(shapes):
        expr = callback(layout, binder, form, True)
        program = f"def total{i} (p : Prop) : Nat := {expr}"
        lines.extend(program.splitlines())
        sites.append((len(lines), lines[-1].index("sorry") + 1))
        term = "by let _proofMemo := 3; exact sorry" if form.startswith("by") else form
        checked = callback(layout, binder, term, False)
        lines.extend(f"def paid{i} (p : Type) : Nat := {checked}".splitlines())
        lines.append(f"#guard paid{i} Nat == 4")
    return "\n".join(lines) + "\n", sites


def aliases():
    lines = ["set_option linter.unusedVariables false", "def fee := 5"]
    sites = []
    forms = itertools.product(("let", "let rec"), ("", " : Type"), ("(x : p)", "(p : p)"))
    for i, (layout, typ, param) in enumerate(forms):
        step = f"{layout} get {param} : Nat := fee; get (by exact sorry)"
        lines.append(f"def value{i} (p : Prop) : Nat := let p{typ} := Nat; {step}")
        sites.append((len(lines), lines[-1].index("sorry") + 1))
        proof = typ.replace("Type", "Prop")
        lines.append(f"def price{i} (p : Type) : Nat := let p{proof} := True; {step}")
        lines.append(f"#guard price{i} Nat == 5")
    return "\n".join(lines) + "\n", sites


SIBLINGS = """\
def base := 6
def bill (p : Type) : Nat := test (by sorry) where
  p : Prop := True
  test (_n : p) : Nat := base
def paid (p : Prop) : Nat := test (by sorry) where
  p : Type := Nat
  test (_n : p) : Nat := base
def billRead (p : Type) : Nat := test (fun _ => base) where
  p : Prop := True
  test (read : p → Nat) : Nat := read (by sorry)
def paidRead (p : Prop) : Nat := test (fun _ => base) where
  p : Type := Nat
  test (read : p → Nat) : Nat := read (by sorry)
def collectCost (p : Prop) : Nat := go Nat where
  go (p : Type) : Nat := let read (f : p → Nat) := f (by sorry); read (fun _ => base)
def collectProof (p : Type) : Nat := go True where
  go (p : Prop) : Nat := let read (f : p → Nat) := f (by sorry); read (fun _ => base)
def readCost (p : Prop) : Nat :=
  let p := Nat
  let call : (p → Nat) → Nat := fun f => f (by sorry)
  call (fun _ => base)
def readProof (p : Type) : Nat :=
  let p := True
  let call : (p → Nat) → Nat := fun f => f (by sorry)
  call (fun _ => base)
"""


ALIASES = """\
def given (x : Nat) := let gain (x : True) := let mid := x; mid; gain True.intro
def rate (x : True) := let gain (x : Nat) := let mid := x; mid; gain (sorry : Nat)
def accepted (x : Nat) := let carry {x : True} := x; carry (x := True.intro)
def amount (x : True) := let carry {x : Nat} := x; carry (x := sorry)
def checked (x : Nat) := verify (x := True.intro) where
  verify {x : True} := x
def cost (x : True) := verify (x := sorry) where
  verify {x : Nat} := x
"""


def points(report):
    return [(d["line"], d["column"]) for d in report["findings"] if d["severity"] == "error"]


class CallbackScopes(unittest.TestCase):
    def check_pairs(self, reader, generate, target, count):
        text, expected = generate()
        report = reader(text)
        file = report["files"][0]
        self.assertEqual(len(expected), count)
        self.assertEqual(points(report), expected)
        self.assertEqual(report["summary"]["checks"], count)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])
        self.assertEqual(file["proof_ranges"], [])
        self.assertEqual(
            [u["references"] for u in file["declarations"][1:]], [[target]] * (2 * count)
        )
        for form in ("text", "markdown", "sarif", "json", "html"):
            self.assertNotIn("_proofMemo", render(report, form))

    def check_scopes(self, reader):
        self.check_pairs(reader, examples, "hourly", 24)
        self.check_pairs(reader, aliases, "fee", 8)
        report = reader(SIBLINGS)
        self.assertEqual(points(report), [(2, 39), (10, 43), (15, 58), (20, 48)])
        self.assertEqual(
            [d["references"] for d in report["files"][0]["declarations"][1:]], [["base"]] * 8
        )
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        report = reader(ALIASES)
        self.assertEqual(report["files"][0]["proof_ranges"], [[1, 1], [3, 3], [5, 6]])
        self.assertEqual(
            points(report),
            [
                (i, line.index("sorry") + 1)
                for i, line in enumerate(ALIASES.splitlines(), 1)
                if "sorry" in line
            ],
        )

    def test_source(self):
        self.check_scopes(lambda text: assess({"Cases.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_scopes(evaluate)
