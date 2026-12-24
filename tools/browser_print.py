"""Print real browser assessments and preserve the interactive review and exports."""

import json

from playwright.sync_api import expect

from lean_assess.engine import assess
from lean_assess.scoring import gate
from lean_assess.web import page
from tools.browser_support import BrowserSession
from tools.report_fixtures import payload


def ledgers(value):
    return {
        f"Ledger{i:02d}.lean": (
            f"def total{i} : Nat := {value}\ntheorem privateProof : True := by trivial\n"
        )
        for i in range(16)
    }


class PrintedReviewTests(BrowserSession):
    def print_view(self, tag, heading, *, paper="A4"):
        p = self.p
        p.emulate_media(media="print")
        expect(p.locator("#printContext h2")).to_have_text(heading)
        expect(p.locator("#printVersion")).to_be_visible()
        for control in ("input", "textarea", "select", "dialog", ".actions", ".pages", "#tabs"):
            expect(p.locator(f"{control}:visible")).to_have_count(0)
        self.assertEqual(p.evaluate("document.documentElement.scrollWidth - innerWidth"), 0)
        text = p.locator("body").inner_text()
        for excluded in (
            "Review changes",
            "View rule",
            "Edit at line",
            "privateProof",
            "querySecret",
        ):
            self.assertNotIn(excluded, text)
        self.capture(tag)
        self.assertTrue(p.pdf(format=paper).startswith(b"%PDF-"))
        p.emulate_media(media="screen")
        expect(p.locator("#printContext")).to_be_hidden()
        return text

    def test_saved_filters_range_and_active_file(self):
        p = self.p
        previous = assess(ledgers("3"))
        report = assess(ledgers("sorry"), baseline=previous)
        report["gate"] = gate(report, fail_on="error")
        raw = json.dumps(report, indent=1)
        p.goto(self.url)
        p.context.set_offline(True)
        self.requests.clear()
        self.press("Open report")
        with p.expect_file_chooser() as chooser:
            self.press("Choose JSON report")
        chooser.value.set_files(payload(raw.encode()))
        expect(p.locator("#saved")).to_be_visible()
        p.locator("#status").select_option("new")
        p.locator("#next").press("Enter")
        p.locator("#items button").last.press("Enter")
        self.press("Export")
        self.press("Print current view")
        expect(p.locator("#modal")).to_be_hidden()
        text = self.print_view("print-last", "Findings · 13–16 of 16 matching · 32 in report")
        self.assertIn("Filters · New", text)
        self.assertIn("Gate failed · 16 new findings at error or higher", text)
        self.assertIn("Ledger15.lean:1:22", text)
        self.assertNotIn("Ledger11.lean", text)
        expect(p.locator("#showing")).to_have_text("13–16 of 16 findings")
        p.locator("[data-view=files]").press("Enter")
        p.locator("#search").fill("Ledger15")
        self.press("Review 2 findings")
        p.locator("#severity").select_option("error")
        p.locator("#dimension").select_option("correctness")
        p.locator("#status").select_option("new")
        text = self.print_view("print-file", "Findings · 1 match · 32 in report", paper="Letter")
        self.assertIn("Correctness · Errors · New · File · Ledger15.lean", text)
        p.locator("#search").fill("querySecret")
        text = self.print_view("print-zero", "Findings · 0 matches · 32 in report")
        self.assertIn("Search active", text)
        self.assertIn("No matching results", text)
        expect(p.locator("#search")).to_have_value("querySecret")
        self.assertEqual(self.download("JSON report"), raw)
        self.assertFalse(self.requests)

    def test_standalone_scope_limit_search_and_expanded_exclusions(self):
        p = self.p
        files = {
            f"Group/Board{i:03d}.lean": "theorem privateProof : True := by\n  trivial\n"
            for i in range(105)
        }
        p.set_viewport_size({"width": 320, "height": 880})
        p.context.set_offline(True)
        report = assess(files)
        p.set_content(page(report))
        p.locator("#inspect").press("Enter")
        text = self.print_view("print-limit", "Scope · Files · 1–100 of 105 in report")
        self.assertIn("Board099.lean", text)
        self.assertNotIn("Board100.lean", text)
        search = p.get_by_label("Search scope")
        search.fill("querySecret")
        text = self.print_view("print-no-file", "Scope · Files · 0 matches · 105 in report")
        self.assertIn("Search active", text)
        search.fill("Board104")
        p.locator("#coverage summary").last.press("Enter")
        text = self.print_view("print-exclusions", "Scope · Files · 1 match · 105 in report")
        self.assertIn("Excluded proof lines: 1–2", text)
        self.assertIn("105 proofs excluded", text)
        expect(search).to_have_value("Board104")
        self.assertEqual(json.loads(self.download("JSON report")), report)
        self.assertFalse(self.requests)

    def test_working_editor_and_search_are_private(self):
        p = self.p
        p.goto(self.url)
        self.press("New assessment")
        source = "def total : Nat := sorry\ntheorem privateProof : True := by trivial"
        editor = p.get_by_label("Lean source")
        editor.fill(source)
        self.press("Assess code")
        expect(p.locator("#items .row")).to_have_count(2)
        p.context.set_offline(True)
        self.requests.clear()
        p.locator("#search").fill("total")
        self.press("Revise code")
        editor.fill(source + "\n-- querySecret")
        text = self.print_view("print-editor", "Findings · 1–2 of 2 matching · 2 in report")
        self.assertIn("Suggested change", text)
        self.assertIn("1 proof excluded", text)
        expect(editor).to_have_value(source + "\n-- querySecret")
        p.keyboard.press("Escape")
        self.assertEqual(self.download("Download Lean file"), source)
        self.assertFalse(self.requests)

    def test_long_path_and_file_declarations_are_not_clipped(self):
        p = self.p
        p.context.set_offline(True)
        path = "Study/" + "Αβ" * 87 + ".lean"
        source = "".join(f"def ticket{i} : Nat := {i}\n" for i in range(101))
        p.set_content(page(assess({path: source})))
        p.locator("[data-view=files]").press("Enter")
        p.locator("#detail summary").last.press("Enter")
        blocks = p.locator(".declarations")
        self.assertGreater(blocks.evaluate("e => e.scrollHeight - e.clientHeight"), 0)
        text = self.print_view("print-long", "Files · 1 in report", paper="Letter")
        self.assertIn(path, text)
        self.assertIn("ticket99 · 100", text)
        self.assertIn("Showing the first 100 units", text)
        p.emulate_media(media="print")
        self.assertLessEqual(blocks.evaluate("e => e.scrollHeight - e.clientHeight"), 1)
        self.assertLessEqual(
            p.locator(".row strong").evaluate("e => e.scrollWidth - e.clientWidth"), 1
        )
        self.assertFalse(self.requests)

    def test_deep_directory_starts_on_the_first_sheet(self):
        p = self.p
        p.context.set_offline(True)
        path = (
            "/".join(f"Segment{i:02d}_" + "AbCd" * 39 + f"End{i:02d}" for i in range(12))
            + "/Leaf.lean"
        )
        self.assertEqual(len(path), 2073)
        p.set_viewport_size({"width": 700, "height": 1030})
        p.set_content(page(assess({path: "def observed : Nat := sorry\n"})))
        p.locator("[data-view=files]").press("Enter")
        p.emulate_media(media="print")
        expect(p.locator("#name")).to_have_text(path)
        expect(p.locator(".intro")).to_have_css("break-inside", "auto")
        self.assertLess(
            p.locator("#summary").evaluate("e => e.getBoundingClientRect().bottom"), 1030
        )
        expect(p.locator(".row")).to_have_css("display", "block")
        expect(p.locator(".file-score")).to_be_visible()
        self.assertTrue(p.pdf(format="A4").startswith(b"%PDF-"))
        p.emulate_media(media="screen")
        expect(p.locator(".row")).to_have_css("display", "grid")
        self.assertFalse(self.requests)
