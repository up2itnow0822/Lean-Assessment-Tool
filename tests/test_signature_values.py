"""A helper carrying a signed receipt can also carry a real transaction amount."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

PREFIX = """set_option linter.unusedVariables false
def relayItem {α : Sort u} (stamp : Nat) (value : α) : α := value
def stampNumber := 8
"""

FORMS = (
    "relayItem {stamp} (item : {typ}) = item",
    "item = (relayItem {stamp} item : {typ})",
    "relayItem {stamp} (show {typ} from item) = item",
    "relayItem {stamp} (let saved := item; saved) = item",
    "relayItem {stamp} (if True then item else item) = item",
    "relayItem (stamp := {stamp}) (value := item) = item",
    "(relayItem {stamp}) item = item",
    "(relayItem) {stamp} item = item",
    "@relayItem {typ} {stamp} (by exact item) = item",
    "relayItem {stamp} item = item ∧ True",
    "True ∧ relayItem {stamp} item = item",
    "True ∧ item = relayItem {stamp} item ∧ True",
    "(item = relayItem {stamp} item) ∧ True",
    "True → item = relayItem {stamp} item",
    "item = relayItem {stamp} item ↔ True",
    "if True then item = relayItem {stamp} item else False",
    "Eq (relayItem {stamp} item) item",
    "@Eq {typ} (relayItem {stamp} item) item",
    "relayItem {stamp} item = item ∧ relayItem {stamp} item = item",
)


def accounts():
    lines: list[str] = [*PREFIX.splitlines()]
    links = {}
    errors = []
    for i, form in enumerate(FORMS):
        for typ in ["True", "Nat"]:
            for suffix, stamp in [("Filled", "stampNumber"), ("Open", "(by exact sorry)")]:
                name = f"item{i}{typ}{suffix}"
                claim = form.format(stamp=stamp, typ=typ)
                lines.append(f"def {name} (item : {typ})")
                line = f"    (_valid : {claim}) : Nat := 19"
                lines.append(line)
                refs = [] if typ == "True" else ["relayItem"]
                if typ == "Nat" and suffix == "Filled":
                    refs.append("stampNumber")
                elif typ == "Nat":
                    errors.extend(
                        (len(lines), col + 1)
                        for col in range(len(line))
                        if line.startswith("sorry", col)
                    )
                links[name] = refs
                value = "True.intro" if typ == "True" else "4"
                lines.append(f"#guard {name} {value} (by simp [relayItem]) == 19")
    return "\n".join(lines) + "\n", links, errors


def amounts():
    cases = [
        "double sorry",
        "double (sorry : Nat)",
        "double (by exact sorry : Nat)",
        "double (show Nat from sorry)",
        "(double) sorry",
        "double (amount := sorry)",
        "double (id sorry)",
        "double (@id Nat (by exact sorry))",
    ]
    lines = [
        "set_option linter.unusedVariables false",
        "def double (amount : Nat) := amount + amount",
    ]
    sites = []
    for i, form in enumerate(cases):
        types = [
            f"{form} = 8",
            f"True ∧ {form} = 8",
            f"{form} = 8 ∧ True",
            f"∀ _ : Unit, {form} = 8",
            f"And True ({form} = 8)",
            f"0 + {form} = 8",
            f"[{form}] = [8]",
            f"({form} : Nat) = 8",
            f"Eq 8 ({form})",
            f"if True then {form} = 8 else False",
        ]
        for j, claim in enumerate(types):
            lines.append(f"def entry{i}_{j} (item : Nat) (_check : {claim}) := item")
            sites.append((len(lines), lines[-1].index("sorry") + 1))
    return "\n".join(lines) + "\n", sites


class SignatureValues(unittest.TestCase):
    def inspect(self, reader):
        code, links, errors = accounts()
        report = reader(code)
        self.assertEqual(locations(report), errors)
        self.assertEqual(report["summary"]["checks"], len(links))
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        actual = references(report)
        self.assertEqual({name: sorted(actual[name]) for name in links}, links)
        code, sites = amounts()
        report = reader(code)
        self.assertEqual(locations(report), sites)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)

    def test_source(self):
        self.inspect(lambda code: assess({"Submitted.lean": code}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.inspect(evaluate)

    def test_changing_an_approval_preserves_the_report(self):
        source = (
            PREFIX
            + """def shipped (paid : True)
    (_check : relayItem 4 (paid : True) = paid) : Nat := 12
#guard shipped True.intro rfl == 12
"""
        )
        baseline = assess({"Orders.lean": source})
        for arg in [
            "(paid : True)",
            "True.intro",
            "(let _coachCode := paid; _coachCode)",
            "(by let _coachCode := stampNumber; exact paid : True)",
            "(show True from let _coachCode := paid; _coachCode)",
        ]:
            with self.subTest(arg=arg):
                changed = source.replace("4 (paid : True)", "(by exact sorry) " + arg)
                report = assess({"Orders.lean": changed}, baseline=baseline)
                self.assertEqual(report["score"], baseline["score"])
                self.assertEqual(report["comparison"]["new"], 0)
                self.assertEqual(references(report)["shipped"], [])
                self.assertFalse(report["summary"]["uncertain_regions"])
                for fmt in ("json", "html", "text", "sarif", "markdown"):
                    self.assertNotIn("_coachCode", render(report, fmt))
