"""Independent warning labels, old-report compatibility and path-sensitive gates."""

import copy
import hashlib
import json
import shutil
import unittest
from pathlib import Path

from lean_assess.compiler import elaborate
from lean_assess.engine import assess, assess_programs
from lean_assess.evidence import Emitter
from lean_assess.formatting import check_layout
from lean_assess.model import Source
from lean_assess.policy import Policy
from lean_assess.proofs import project
from lean_assess.render import render, sarif
from lean_assess.scoring import gate
from lean_assess.web import _review

FIXTURES = Path(__file__).with_name("fixtures") / "moves.json"
DECK = json.loads(FIXTURES.read_bytes())
TARGETS = {"trailing spaces": "FMT001", "over 120 columns": "FMT003", "missing value": "COR001"}
POLICY = Policy(line_length=120)
SOURCE = "def fee : Nat := sorry\n"
# Missing documentation is a separate warning in the default rubric.
HOLES = Policy(ignore=("CLR001",))


def examples(side):
    sources = {}
    for file in side["files"]:
        fixture = DECK["fixtures"][file["fixture"]]
        sources[file["path"]] = fixture["source"]
    return sources


def labels(side, report):
    expected = {
        (i["path"], i["line"], i["column"], TARGETS[i["condition"]]): i["id"]
        for i in side["issues"]
    }
    observed = {
        (f["path"], f["line"], f["column"], f["rule"]): f["fingerprint"]
        for f in report["findings"]
        if f["rule"] in TARGETS.values()
    }
    return expected, observed


def edges(first, second, report):
    return {
        (first[hint["previous"]["fingerprint"]], second[hint["current"]])
        for hint in report["comparison"].get("possible_moves", [])
        if hint["previous"]["rule"] in TARGETS.values()
    }


class LabelledMoves(unittest.TestCase):
    def check_locations(self, side, report):
        expected, observed = labels(side, report)
        self.assertEqual(expected.keys(), observed.keys())
        return {fp: expected[slot] for slot, fp in observed.items()}

    def check_pair(self, pair):
        before, after = pair["before"], pair["after"]
        old = assess(examples(before), POLICY)
        new = assess(examples(after), POLICY, old)
        reverse = assess(examples(before), POLICY, new)
        a, b = self.check_locations(before, old), self.check_locations(after, new)
        expected = {(m["before"], m["after"]) for m in pair["expected_hints"]}
        self.assertEqual(edges(a, b, new), expected)
        self.assertEqual(edges(b, a, reverse), {(j, i) for i, j in expected})
        same = {(m["before"], m["after"]) for m in pair["retained"]}
        self.assertEqual({(a[fp], b[fp]) for fp in a.keys() & b.keys()}, same)
        self.assertEqual(assess(dict(reversed(examples(after).items())), POLICY, old), new)
        self.check_legacy(old, new, after)

    def check_legacy(self, old, new, after):
        legacy = copy.deepcopy(old)
        for finding in legacy["findings"]:
            finding.pop("move_key", None)
        plain = assess(examples(after), POLICY, legacy)
        expected = copy.deepcopy(new)
        expected["comparison"].pop("possible_moves", None)
        self.assertEqual(plain, expected)
        self.assertEqual(gate(plain, fail_on="info"), gate(new, fail_on="info"))
        self.assertEqual(sarif(plain)["runs"][0]["results"], sarif(new)["runs"][0]["results"])

    def test_independent_pairs(self):
        self.assertEqual(
            hashlib.sha256(FIXTURES.read_bytes()).hexdigest(),
            "889df0a46503a12980022f218209a2ed310b3ce73b7aa6453fdb89a028aa8f15",
        )
        for pair in DECK["pairs"]:
            with self.subTest(case=pair["id"]):
                self.check_pair(pair)


class MoveContracts(unittest.TestCase):
    def test_same_scope_same_warning_across_two_files(self):
        original = {"A.lean": SOURCE, "B.lean": "def tax : Nat := 1"}
        before = assess(original)
        edited = {"A.lean": "-- moved", "B.lean": original["B.lean"] + "\n" + SOURCE}
        report = assess(edited, baseline=before)
        comparison = report["comparison"]
        self.assertEqual(comparison["out_of_scope"], 0)
        self.assertEqual(comparison["score_delta"], 0)
        self.assertFalse(gate(report, fail_on="error")["passed"])
        error = next(h for h in comparison["possible_moves"] if h["previous"]["rule"] == "COR001")
        self.assertEqual(error["previous"]["path"], "A.lean")
        self.assertIn(error["previous"]["fingerprint"], comparison["resolved_fingerprints"])
        self.assertEqual(error["current"], report["findings"][0]["fingerprint"])
        observations = {path: [] for path in edited}
        for d in before["findings"]:
            observations[d["path"]].append([d["fingerprint"], d["rule"], d["line"], d["move_key"]])
        previous = {"overall": before["score"]["overall"], "observations": observations}
        self.assertEqual(_review({"files": edited, "previous": previous}), report)

    def test_different_literal_or_hole(self):
        hidden = "customer note  73914"
        value = f'def label : String := "{hidden}"  '
        before = assess({"Old.lean": value})
        current = assess({"New.lean": value}, baseline=before)
        self.assertTrue(current["comparison"]["possible_moves"])
        for kind in ("text", "markdown", "json", "html", "sarif"):
            self.assertNotIn(hidden, render(current, kind))
        for edited in (value.replace("  7", " 7"), value.replace("9", "3")):
            r = assess({"New.lean": edited}, baseline=before)
            self.assertNotIn("possible_moves", r["comparison"])

    def test_outside_scope(self):
        old = assess({"A.lean": SOURCE}, HOLES)
        report = assess({"B.lean": SOURCE}, HOLES, old)
        comparison = report["comparison"]
        self.assertEqual(comparison["out_of_scope"], 1)
        self.assertEqual(comparison["resolved"], 0)
        self.assertIsNone(comparison["score_delta"])
        self.assertEqual(len(comparison["possible_moves"]), 1)
        self.assertEqual(report["findings"][0]["state"], "new")
        self.assertFalse(gate(report, fail_on="error")["passed"])

    def test_bad_key_or_attempt_to_pair_a_different_rule(self):
        old = assess({"A.lean": SOURCE}, HOLES)
        item = old["findings"][0]
        key = item["move_key"]
        for value in (None, False, [], {}, "", "a" * 31, "b" * 33, "P" * 32, key + "\n"):
            item["move_key"] = value
            with self.assertRaisesRegex(ValueError, "move key"):
                assess({"B.lean": SOURCE}, HOLES, old)
        item.update(move_key=key, rule="COR002")
        r = assess({"B.lean": SOURCE}, HOLES, old)
        self.assertNotIn("possible_moves", r["comparison"])

    def test_previous_keys_need_a_named_program_at_the_location(self):
        text = """@[export bill]
def price : Fin 4 := by
  have : True := by
    trivial
  exact sorry
theorem p : True := by
  have h : True := by trivial
  exact h"""
        before = assess({"A.lean": text}, HOLES)
        source = {"B.lean": text}
        correct = assess(source, HOLES, before)
        self.assertEqual(len(correct["comparison"]["possible_moves"]), 2)
        for field, value in (
            ("line", 3),
            ("line", 4),
            ("line", 7),
            ("line", 8),
            ("line", 2**53),
            ("column", False),
            ("declaration", "missing"),
            ("declaration", "<example>"),
        ):
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                bad = copy.deepcopy(before)
                bad["findings"][0][field] = value
                assess(source, HOLES, bad)
        for field, value in (
            ("proof_ranges", 5),
            ("proof_ranges", [[7, 5]]),
            ("embedded_ranges", ["1234"]),
            ("declarations", [{"line": 1}]),
            ("declarations", [None]),
        ):
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                bad = copy.deepcopy(before)
                bad["files"][0][field] = value
                assess(source, HOLES, bad)
        bad = copy.deepcopy(before)
        bad["files"][0]["declarations"][0]["end_line"] = 9
        bad["findings"][0]["line"] = 7
        with self.assertRaises(ValueError):
            assess(source, HOLES, bad)

    def test_no_anonymous_or_module_hints(self):
        report = assess({"Test.lean": "example : Nat := sorry\n#guard False"})
        self.assertTrue(report["findings"])
        self.assertTrue(all("move_key" not in f for f in report["findings"]))

    def test_no_line_links_owned_by_an_unrelated_declaration(self):
        for code, first, second in (
            ("FMT002", "def item\t: Nat := 1", "def cost\t: Nat := 5"),
            (
                "FMT003",
                'def item : String := "' + "a" * 110 + '"',
                'def cost : String := "' + "b" * 110 + '"',
            ),
            ("SEC006", 'def item : String := "A\u202e"', 'def cost : String := "B\u202e"'),
        ):
            suffix = " def always : Nat := 7"
            old = assess({"Old.lean": first + suffix}, HOLES)
            current = assess({"New.lean": second + suffix}, HOLES, old)
            self.assertEqual([x["rule"] for x in current["findings"]], [code])
            self.assertNotIn("possible_moves", current["comparison"])

    def test_spanning_literal_guard_or_comment_precedes_a_named_program(self):
        for prefix in (
            'def item : String := "first\n' + "A" * 104 + '"',
            '#guard ("' + "A" * 98 + '").length == 98',
            "/- " + "A" * 102 + " -/",
        ):
            value = prefix + " def always : Nat := 7"
            old = assess({"Old.lean": value}, HOLES)
            now = assess({"New.lean": value.replace("A", "B")}, HOLES, old)
            self.assertEqual([d["rule"] for d in now["findings"]], ["FMT003"])
            self.assertNotIn("possible_moves", now["comparison"])

    def test_direction_control_belongs_to_the_declaration(self):
        for value, eligible in (
            ('def item : String := "A\u202e"', True),
            ('def item : String := "A" -- \u202e', False),
        ):
            old = assess({"Old.lean": value}, HOLES)
            now = assess({"New.lean": value}, HOLES, old)
            self.assertEqual([d["rule"] for d in now["findings"]], ["SEC006"])
            self.assertEqual("possible_moves" in now["comparison"], eligible)

    def test_link_targets_require_a_program_kind(self):
        for kind in ("theorem", "lemma", "example", "#guard", "syntax", "unknown"):
            old = assess({"Old.lean": SOURCE}, HOLES)
            old["files"][0]["declarations"][0]["kind"] = kind
            with self.assertRaises(ValueError):
                assess({"New.lean": SOURCE}, HOLES, old)

    def test_instance_priority_and_qualified_names(self):
        for annotation in ("90", "(low + 1)"):
            prefix = f"instance (priority := {annotation}) "
            body = " : Inhabited Nat where\n  default := sorry"
            old = "namespace Billing\n" + prefix + "«sampler»" + body + "\nend Billing"
            now = prefix + "Billing.sampler" + body
            before = assess({"Old.lean": old}, HOLES)
            current = assess({"New.lean": now}, HOLES, before)
            hints = current["comparison"]["possible_moves"]
            self.assertEqual([h["previous"]["rule"] for h in hints], ["COR001"])
            changed = prefix.replace(annotation, "95") + "Billing.sampler" + body
            other = assess({"New.lean": changed}, HOLES, before)
            self.assertNotIn("possible_moves", other["comparison"])

    @unittest.skipUnless(shutil.which("lean"), "Lean is optional")
    def test_repeated_failing_guard_is_not_a_named_definition(self):
        old = Source("Old.lean", "def shipped : Bool := false\n#guard shipped\n")
        new = Source("New.lean", "def paid : Bool := false\n#guard paid\n")
        before = assess_programs([project(old, elaborate(old))], HOLES)
        after = assess_programs([project(new, elaborate(new))], HOLES, before)
        self.assertEqual([d["rule"] for d in after["findings"]], ["COR011"])
        self.assertNotIn("move_key", after["findings"][0])
        self.assertNotIn("possible_moves", after["comparison"])
        self.assertFalse(gate(after, fail_on="error")["passed"])

    def test_one_digest_per_projected_declaration(self):
        source = "def lengths (n : Nat) :=\n" + "  let x:=n  \n" * 500 + "  x"
        result = Emitter(project(Source("App.lean", source)), Policy())
        check_layout(result)
        self.assertEqual(len(result.findings), 1000)
        self.assertEqual(len(result.program_keys), 1)
        self.assertEqual(len({row["move_key"] for row in result.findings}), 1000)

    @unittest.skipUnless(shutil.which("lean"), "Lean is optional")
    def test_compiler_and_edited_proof(self):
        code = "def fee : Nat := sorry\n"
        old = Source("Old.lean", "theorem h : True := trivial\n" + code)
        new = Source("New.lean", "theorem h : True := by\n  sorry\n" + code)
        before = assess_programs([project(old, elaborate(old))], HOLES)
        after = assess_programs([project(new, elaborate(new))], HOLES, before)
        self.assertEqual(after["mode"], "trusted")
        self.assertEqual(after["summary"]["proofs_excluded"], 1)
        self.assertEqual(after["summary"]["findings"], 1)
        self.assertEqual(after["findings"][0]["line"], 3)
        self.assertEqual(after["comparison"]["possible_moves"][0]["previous"]["line"], 2)
        self.assertFalse(gate(after, fail_on="error")["passed"])
