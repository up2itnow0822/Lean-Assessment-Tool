"""A named agreement can fix an earlier default before the call is saved."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

# Each expression computes seven. When a type is still open, the rate
# in the other branch fixes it, retaining the dependency on base.
OPEN = [
    "[7].getD (fallback := 0) (i := (0:Nat))",
    "[7].getD (fallback := 0) (0:Nat)",
    "#[7].getD (v₀ := 0) (i := (0:Nat))",
    "@Array.getD _ #[7] 0 0",
    "([7].map id).head!",
    "([6].map (fun x => x + 1)).head!",
    "#[7].toList.head!",
    "[7].toArray.back!",
    "(List.take 1 [7]).head!",
    "Id.run do let a ← pure 7; return a",
    "if let some a := some (7:Nat) then a else 0",
    "(if true then some 7 else none).getD 0",
    "(if true then (7,8) else (0,0)).1",
    "(if true then [7] else []).head!",
    "let f := fun x => (x, 2); (f 7).1",
    "(fun x => (x, 2)) 7 |>.1",
    "(fun x => [x]) 7 |>.head!",
    "(fun x => some x) 7 |>.getD 4",
    "@Prod.fst _ _ (7,2)",
    "(@Prod.mk _ Nat 7 2).fst",
    "(@Option.some _ 7).getD 2",
    "Id.run do let x := 7; return x",
    "Id.run do let x := 6; return x + 1",
    "Id.run do let x : _ := 5; let y := 2; return x.add y",
    "let base := 6; base.add 1",
    "let base := 6; base.succ",
    "(some 7).getD 0",
    "Option.getD (some 7) 0",
    "[7].headD 0",
    "List.headD [7] 0",
    "let xs := [7]; xs.headD 0",
    "List.getLastD [0, 7] 0",
    "#[7].getD 0 0",
    "Array.getD #[7] 0 0",
    "(7, (9 : Nat)).1",
    "Prod.fst (7, (9 : Nat))",
    "let pair := ((4 : Nat), 7); pair.2",
    "([7].head?).getD 0",
    "(some (7, (9 : Nat))).getD (0, 0) |>.fst",
    "Id.run do let (u, _) := ((match true with | _ => 7), 8); return u",
]
FIXED = [
    "[7].getD (fallback := (0:Nat)) (i := 0)",
    "[7].getD (fallback := (0:Nat)) 0",
    "#[7].getD (v₀ := (0:Nat)) (i := 0)",
    "@Array.getD Nat #[7] 0 0",
    "Id.run do let a ← pure (7 : Nat); return a",
    "(if true then (7,8) else ((0:Nat),0)).1",
    "(@Prod.mk Nat _ 7 2).fst",
    "(@Option.some Nat 7).getD 2",
    "Id.run do let x : Nat := 7; return x",
    "Id.run do let x : Nat := 6; return x + 1",
    "(some (7 : Nat)).getD 0",
    "Option.getD (some (7 : Nat)) 0",
    "[7].headD (0 : Nat)",
    "List.headD [(7 : Nat)] 0",
    "Array.getD #[(7 : Nat)] 0 0",
    "((7 : Nat), 9).1",
    "Prod.snd (9, (7 : Nat))",
    "let pair := ((7 : Nat), 9); pair.1",
    "Id.run do let (u, _) := (7, 8); return u",
]
AGREEMENTS = [
    "(let currency : _ := rate; currency = 7)",
    "(have currency : _ := rate; currency = 7)",
    "(let same := fun x => (x : _) = 7; same (x := rate))",
    "(match some rate with | some cost => cost | none => 0) = 7",
    "(match rate with | x => x) = 7",
    "(if let some price := some rate then price else 0) = 7",
    "(if let p := rate; p == 7 then 1 else 0) = 1",
    "(if let p := rate; p == 7 then (7:Nat) else rate) = 7",
]

EVIDENCE = "(by let _reviewCode := approvalCode; exact sorry)"
VALUE = "(by exact sorry)"


# Each argument is seven. The result of the last comparison determines
# whether saving the function also supplies the base price.
COMPARISONS = [
    ("(x : _) = 7", True),
    ("(x : _) = (7:Nat)", False),
    ("7 = id (x : _)", True),
    ("(7:Nat) = id (x : _)", False),
    ("(let y : _ := x; id y) = (7:Nat)", False),
    ("let y : _ := x; id y = (7:Nat)", False),
    ("(let y := x; y) = 7", True),
    ("(let y := x; y+1) = (8:Nat)", True),
    ("(x : _) + 1 = (8:Nat)", False),
    ("x + (1:Nat) = 8", False),
    ("x + 1 = 8", True),
    ("Eq (x+1) (8:Nat)", True),
    ("Eq (8:Nat) (x+1)", False),
    ("Eq (id x) (7:Nat)", False),
    ("id (x+1) = (8:Nat)", True),
    ("(x, 1).1 = (7:Nat)", False),
    ("[x].head! = (7:Nat)", False),
    ("(some x).getD 1 = 7", True),
    ("(some x).getD (1:Nat) = 7", False),
]


def functions():
    cases = []
    for body, inferred in COMPARISONS:
        cases.append((f"(let same := fun x => {body}; same (x := rate))", inferred))
        cases.append((f"((fun (x : _) => {body}) rate)", inferred))
    # Applying a lambda inline removes its input binder. The type of
    # that binder is still present in a saved function.
    cases.append(("(let f := fun x => x.succ = 8; f rate)", True))
    cases.append(("((fun x => x.succ = 8) rate)", False))
    cases.append(("(rate |> (fun x => x.succ = 8) : Prop)", False))
    cases.append(("(id ((fun x => x.succ = 8) rate))", True))
    # Only the outermost application reduces. With a third application
    # the type of an unused parameter survives inside the expression.
    for depth in (2, 3, 31, 38):
        nested = "(fun x => " * depth + "x = (7:Nat)" + ") rate" * depth
        cases.append((nested, depth >= 3))
    return cases


def orders(fixed=False, *, local_functions=False):
    cases = [(s, True) for s in AGREEMENTS]
    cases.extend((f"(if True then ({expr}) else rate) = 7", True) for expr in OPEN)
    cases.extend((f"(if True then ({expr}) else rate) = 7", False) for expr in FIXED)
    if local_functions:
        cases = functions()
    lines = [
        "set_option linter.unusedVariables false",
        "def approvalCode := 87",
        "def service := 5",
    ]
    sites = []
    for i, (domain, inferred) in enumerate(cases):
        test = domain.replace("rate", "7")
        lines.extend(
            [
                f"def price{i} (base : Nat) (rate : Nat := base)",
                f"    (agreed : {domain}) (approved : True) (fee : Nat) := base + rate + fee",
                f"def order{i} : Nat :=",
                f"  let finish := price{i} (agreed := (by rfl : {test}))",
            ]
        )
        amount = "service" if fixed else VALUE
        base = "" if inferred else "4 "
        lines.append(f"  finish {base}{EVIDENCE} {amount}")
        if fixed:
            lines.append(f"#guard order{i} == {19 if inferred else 13}")
        else:
            sites.append((len(lines), lines[-1].rindex("sorry") + 1))
    return "\n".join(lines) + "\n", sites


def source(text, baseline=None):
    return assess({"Prices.lean": text}, baseline=baseline)


class LocalPrices(unittest.TestCase):
    def check_reader(self, reader, local_functions=False):
        original, sites = orders(local_functions=local_functions)
        pending = reader(original)
        text, _ = orders(True, local_functions=local_functions)
        repaired = reader(text, pending)
        self.assertEqual(locations(pending), sites)
        self.assertEqual(locations(repaired), [])
        self.assertEqual(repaired["summary"]["checks"], len(sites))
        self.assertFalse(repaired["summary"].get("unconfirmed_checks"))
        self.assertFalse(gate(pending, fail_on="error")["passed"])
        self.assertTrue(gate(repaired, fail_on="error")["passed"])
        for report in [pending, repaired]:
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            refs = references(report)
            for i in range(len(sites)):
                targets = [f"price{i}"]
                if report is repaired:
                    targets.append("service")
                self.assertCountEqual(refs[f"order{i}"], targets, i)
            for kind in ("text", "json", "markdown", "html", "sarif"):
                self.assertNotIn("_reviewCode", render(report, kind))

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_reader(evaluate)

    def test_comparisons(self):
        self.check_reader(source, True)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_comparisons_lean(self):
        self.check_reader(evaluate, True)

    def test_only_approval_changed(self):
        text, _ = orders(True)
        original = source(text.replace(EVIDENCE, "True.intro"))
        changed = source(text, original)
        self.assertEqual(original["score"], changed["score"])
        self.assertEqual(changed["comparison"]["new"], 0)
        self.assertEqual(changed["comparison"]["resolved"], 0)
