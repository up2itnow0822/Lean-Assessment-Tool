"""Inspect recorded policy and follow tentative cross-file links without source access."""

from copy import deepcopy

from playwright.sync_api import expect

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.scoring import gate
from lean_assess.web import page
from tests.test_documents import PAGE
from tools.browser_support import BrowserSession
from tools.report_fixtures import encoded, payload

EXCLUSION = "Build/[old] </code><img src=x>.lean"
EARLIER = "α Old <em>.lean"
DESTINATION = "New/Billing.lean"


def comparison():
    code = "\n".join(f"def fee{i} : Nat := sorry" for i in range(32))
    settings = Policy(
        line_length=71, ignore=("CLR001",), exclude=(EXCLUSION,), source_roots=("New",)
    )
    before = assess({EARLIER: code}, settings)
    report = assess({DESTINATION: code}, settings, before)
    report["gate"] = gate(report, fail_on="warning", minimum=72, thresholds={"security": 93})
    return report


class AuditReview(BrowserSession):
    def setUp(self):
        super().setUp()
        self.p.goto(self.url)
        self.p.context.set_offline(True)
        self.requests.clear()
        self.report = comparison()

    def open_json(self):
        self.press("Open report")
        self.p.locator("#modal input[type=file]").set_input_files(payload(encoded(self.report)))
        expect(self.p.locator("#modal")).to_be_hidden()
        expect(self.p.locator("#saved")).to_be_visible()

    def test_saved_report_links_jump_past_first_page(self):
        self.open_json()
        p = self.p
        p.set_viewport_size({"width": 320, "height": 780})
        # All 32 program holes moved. The module-wide cohesion warning cannot move.
        self.assertEqual(self.report["findings"][-1]["rule"], "COH002")
        self.assertNotIn("move_key", self.report["findings"][-1])
        expect(p.locator(".changes")).to_contain_text("33 new")
        expect(p.locator(".changes")).to_contain_text("32 possible moves")
        p.locator("#search").fill("no matching item")
        self.press("Review changes")
        moves = p.locator(".moves")
        expect(moves.locator(".resolved")).to_have_count(25)
        self.press("Show more possible moves")
        expect(moves.locator(".resolved")).to_have_count(32)
        expect(moves).to_contain_text(f"{EARLIER}:32")
        self.assertFalse(p.locator(".moves em").count())
        self.assertTrue(p.locator("#modal").evaluate("e=>e.scrollWidth<=e.clientWidth"))
        self.capture("moves-small")
        moves.get_by_role("button", name="Open current finding").last.press("Enter")
        expect(p.locator("#detail")).to_be_focused()
        expect(p.locator("#detail")).to_contain_text(f"{DESTINATION}:32:")
        expect(p.locator("#detail")).to_contain_text(f"{EARLIER}:32")
        expect(p.locator("#showing")).to_have_text("25–33 of 33 findings")
        expect(p.locator("#search")).to_have_value("")
        self.assertEqual(self.download("JSON report").encode(), encoded(self.report))
        self.assertFalse(self.requests)

    def inspect_policy(self):
        p = self.p
        self.press("Inspect policy")
        policy = p.locator("#modal .policy")
        expect(policy).to_be_focused()
        expect(policy).to_contain_text(EXCLUSION)
        expect(policy).to_contain_text("New")
        expect(policy).to_contain_text("CLR001")
        expect(policy.locator("dt")).to_have_count(8)
        expect(policy.locator("dd").first).to_have_text("71")
        expect(p.locator("#modal")).to_contain_text("Overall 72 · Security 93")
        self.assertFalse(p.locator("#modal img").count())
        self.assertTrue(p.locator("#modal").evaluate("e=>e.scrollWidth<=e.clientWidth"))
        self.capture("policy-" + str((p.viewport_size or {})["width"]))
        p.keyboard.press("Escape")

    def test_visible_policy_in_json_standalone_and_print(self):
        self.open_json()
        for width in (1366, 320):
            self.p.set_viewport_size({"width": width, "height": 880})
            if width == 320:
                self.p.goto("about:blank")
                self.p.set_content(page(self.report))
            self.inspect_policy()
            self.p.emulate_media(media="print")
            printed = self.p.locator("#printPolicy")
            for item in (
                EXCLUSION,
                "New",
                "Line length 71",
                "Security 93",
                "Gate failed",
                "CLR001",
            ):
                expect(printed).to_contain_text(item)
            expect(self.p.locator("#detail")).to_contain_text(EARLIER)
            self.p.emulate_media(media="screen")
            self.assertLessEqual(self.p.evaluate("document.documentElement.scrollWidth"), width)
        self.assertFalse(self.requests)

    def reject(self, record):
        self.p.locator("#modal input[type=file]").set_input_files(payload(encoded(record)))
        expect(self.p.get_by_role("alert")).to_contain_text("disagree")
        expect(self.p.locator(".picker")).to_be_focused()

    def test_move_targets_need_named_program_locations(self):
        source = """@[export bill]
def price : Fin 4 := by
  have : True := by
    trivial
  exact sorry
theorem p : True := by
  have h : True := by trivial
  exact h"""
        self.report = assess({DESTINATION: source}, baseline=assess({EARLIER: source}))
        file = self.report["files"][0]
        self.assertEqual(file["declarations"][0]["prefix_line"], 1)
        self.assertEqual(file["embedded_ranges"], [[3, 3, 4, 12]])
        self.assertEqual(file["proof_ranges"], [[6, 8]])
        self.assertEqual(len(self.report["comparison"]["possible_moves"]), 3)
        self.open_json()
        self.press("Open report")
        for patch in (
            {"line": 3},
            {"line": 4},
            {"line": 6},
            {"line": 999},
            {"declaration": "absent"},
            {"declaration": "<example>"},
        ):
            variant = deepcopy(self.report)
            variant["findings"][0].update(patch)
            self.reject(variant)
        for field, value in (
            ("prefix_line", 2),
            ("end_line", 1),
            ("kind", "#guard"),
            ("kind", "theorem"),
            ("kind", "unknown"),
        ):
            variant = deepcopy(self.report)
            variant["files"][0]["declarations"][0][field] = value
            self.reject(variant)
        inside = deepcopy(self.report)
        inside["files"][0]["declarations"][0]["end_line"] = 9
        inside["findings"][0]["line"] = 7
        self.reject(inside)
        self.p.keyboard.press("Escape")
        self.assertEqual(self.download("JSON report").encode(), encoded(self.report))
        self.assertFalse(self.requests)

    def test_inconsistent_earlier_locations_are_rejected(self):
        self.open_json()
        self.press("Open report")
        for field, value in (
            ("path", "not-in-baseline.lean"),
            ("rule", "COR002"),
            ("fingerprint", self.report["findings"][0]["fingerprint"]),
            ("move_key", "0" * 32),
        ):
            variant = deepcopy(self.report)
            variant["comparison"]["possible_moves"][0]["previous"][field] = value
            self.reject(variant)
        duplicate = deepcopy(self.report)
        hints = duplicate["comparison"]["possible_moves"]
        hints[1] = hints[0]
        self.reject(duplicate)
        impossible = deepcopy(self.report)
        self.assertEqual(impossible["comparison"]["out_of_scope"], 33)
        impossible["comparison"]["out_of_scope"] = len(hints) - 1
        self.reject(impossible)
        before = {"A.lean": "def volume : Nat := sorry", "B.lean": "def cube : Nat := 3"}
        after = {"A.lean": "-- moved", "B.lean": before["A.lean"]}
        conflict = assess(after, baseline=assess(before))
        conflict["comparison"]["possible_moves"][0]["previous"]["line"] += 1
        self.reject(conflict)
        self.p.keyboard.press("Escape")
        self.assertEqual(self.download("JSON report").encode(), encoded(self.report))
        self.assertFalse(self.requests)


class DocumentReview(BrowserSession):
    def test_edit_only_the_value_after_the_document(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 790})
        p.goto(self.url)
        self.press("New assessment")
        source = p.get_by_label("Lean source")
        source.fill(PAGE)
        self.press("Assess code")
        expect(p.locator("#items .row")).to_have_count(1)
        expect(p.locator("#detail")).to_contain_text("Unfinished program")
        self.assertNotIn("PRIVATE_DOCUMENT_BODY", self.download("Interactive HTML report"))
        p.get_by_role("button", name="Edit at line 13", exact=True).press("Enter")
        expect(source).to_be_focused()
        text = source.evaluate(
            "t=>[t.value.slice(0,t.selectionStart),t.value.slice(t.selectionStart,t.selectionEnd)]"
        )
        self.assertEqual(text, [PAGE.rsplit("sorry", 1)[0], "sorry"])
        p.keyboard.insert_text("10")
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("1 resolved")
        self.assertEqual(
            self.download("Download Lean file"),
            PAGE.replace("minutes : Nat := sorry", "minutes : Nat := 10"),
        )
        self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), 320)

    def test_standalone_document_scope(self):
        p = self.p
        p.context.set_offline(True)
        p.set_content(page(assess({"Guide.lean": PAGE})))
        self.press("Scope")
        p.locator("#coverage details summary").first.press("Enter")
        expect(p.locator("#coverage details")).to_contain_text("document starts: 2")
        expect(p.locator("#coverage details")).to_contain_text("Excluded proof lines: 11")
        self.capture("document-scope")
        self.assertNotIn("PRIVATE_DOCUMENT_BODY", self.download("JSON report"))
        self.assertEqual(self.requests, [])
