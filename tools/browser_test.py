"""Run with python -m unittest tools.browser_test after installing Playwright and Chromium."""

import json
import zipfile
from pathlib import Path

from playwright.sync_api import expect

from lean_assess.engine import assess
from lean_assess.scoring import gate
from lean_assess.web import page
from tests.test_decisions import routes
from tools.browser_support import BrowserSession

ROOT = Path(__file__).resolve().parents[1]


class BrowserTests(BrowserSession):
    def test_overview_and_accessible_navigation(self):
        p = self.p
        p.goto(self.url)
        expect(p.locator("#name")).to_have_text("Parcel.lean")
        self.capture("desktop")
        p.locator('[data-dimension="security"]').click()
        expect(p.locator(".row")).to_have_count(2)
        p.locator("#items button").nth(1).click()
        expect(p.locator("#detail")).to_contain_text("unsafeCast")
        p.locator("#detail button", has_text="View rule ").click()
        expect(p.locator("#body .entry")).to_have_count(1)
        p.keyboard.press("Escape")
        self.press("Scoring")
        expect(p.locator("#modal")).to_contain_text("weighted mean")
        self.press("Close")
        self.press("Clear filters")
        p.locator("#severity").select_option("info")
        p.locator("#search").fill("Boolean")
        expect(p.locator(".row")).to_have_count(1)
        p.locator("[data-view=files]").click()
        expect(p.locator("#detail")).to_contain_text("Declarations")
        p.locator("[data-view=scope]").click()
        p.locator("#coverage summary").first.click()
        expect(p.locator("#coverage details")).to_contain_text("Excluded proof lines")
        p.locator("[data-view=findings]").click()
        for width in (1280, 1024, 840, 768, 480, 390, 320):
            p.set_viewport_size({"width": width, "height": 840})
            self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), width)
            if width == 390:
                self.capture("mobile")

    def test_paste_review_and_export(self):
        p = self.p
        p.goto(self.url)
        self.press("New assessment")
        self.press("Assess code")
        expect(p.locator(".problem")).to_contain_text("Paste")
        p.locator("textarea").fill("theorem t : True := by sorry\ndef x : Nat := sorry")
        self.capture("new-assessment")
        self.press("Assess code")
        expect(p.locator("#name")).to_have_text("Input.lean")
        expect(p.locator("#detail")).to_contain_text("Unfinished program")
        self.press("Export")
        with p.expect_download() as transfer:
            self.press("JSON report")
        result = json.loads(transfer.value.path().read_text())
        self.assertEqual(result["summary"]["proofs_excluded"], 1)
        self.assertEqual(result["score"]["severity"]["error"], 1)
        self.press("Export")
        with p.expect_download() as transfer:
            self.press("Interactive HTML report")
        doc = transfer.value.path().read_text()
        self.assertIn("connect-src 'none'", doc)
        self.assertIn("COR001", doc)

    def test_edit_interpolation_without_changing_markup_or_proof(self):
        p = self.p
        p.goto(self.url)
        self.press("New assessment")
        text = """/-- Dispatch label. -/
def label : Html := html%{<p>🚚 PRIVATE_MARKER sorry ( {(sorry : String)}</p>}
theorem hidden : True := by sorry"""
        source = p.get_by_label("Lean source")
        source.fill(text)
        self.press("Assess code")
        expect(p.locator("#items .row")).to_have_count(1)
        expect(p.locator("#detail")).to_contain_text("Unfinished program")
        self.assertNotIn("PRIVATE_MARKER", self.download("Interactive HTML report"))
        self.press("Edit at line 2")
        selection = source.evaluate(
            "t => [t.value.slice(0,t.selectionStart),"
            "t.value.slice(t.selectionStart,t.selectionEnd)]"
        )
        self.assertEqual(selection, [text.split("(sorry")[0] + "(", "sorry"])
        p.keyboard.insert_text('"Delivered"')
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("0 new · 0 retained · 1 resolved")
        self.assertEqual(
            self.download("Download Lean file"), text.replace("(sorry", '("Delivered"')
        )

    def test_edit_nested_conditions_at_their_respective_starts(self):
        p = self.p
        p.goto(self.url)
        self.press("New assessment")
        source = p.get_by_label("Lean source")
        branch = "if (if «α📄»\n      then true else false)\n  then 9 else 9"
        text = (
            "/-- Show the handling charge. -/\n"
            f"def handling («α📄» : Bool) : Nat :=\n  {branch}\n"
            "theorem hidden : True := by sorry"
        )
        source.fill(text)
        self.press("Assess code")
        rows = p.locator("#items .row")
        expect(rows).to_have_count(2)
        for rule, index in (("CON005", 0), ("CON001", 4)):
            rows.filter(has_text=rule).click()
            expect(p.locator("#detail pre")).to_contain_text("if ( if")
            self.press("Edit at line 3")
            expect(source).to_be_focused()
            selection = source.evaluate(
                "t => [t.value.slice(0,t.selectionStart),"
                "t.value.slice(t.selectionStart,t.selectionEnd)]"
            )
            start = text.index(branch) + index
            self.assertEqual(selection, [text[:start], "if"])
            p.keyboard.press("Escape")
        self.press("Edit at line 3")
        fixed = text.replace(branch, "9")
        source.fill(fixed)
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("0 new · 0 retained · 2 resolved")
        self.assertEqual(self.download("Download Lean file"), fixed)

    def test_correct_literal_from_source_warning(self):
        p = self.p
        p.goto(self.url)
        self.press("New assessment")
        source = p.get_by_label("Lean source")
        source.fill(
            "/-- Count of seats. -/\ndef seats : Nat := -12\ntheorem hidden : True := by sorry"
        )
        self.press("Assess code")
        expect(p.locator("#detail")).to_contain_text("Likely literal type mismatch")
        expect(p.locator("#detail")).to_contain_text("a nonnegative whole number")
        self.capture("literal")
        self.press("Edit at line 2")
        self.assertEqual(
            source.evaluate("t => t.value.slice(t.selectionStart,t.selectionEnd)"), "-12"
        )
        p.keyboard.insert_text("12")
        self.press("Compare revision")
        expect(p.locator("#total")).to_have_text("100")
        expect(p.locator(".changes")).to_contain_text("0 new · 0 retained · 1 resolved")

    def test_multi_file_input(self):
        p = self.p
        p.goto(self.url)
        self.press("New assessment")
        files = sorted((ROOT / "examples" / "Dispatch").glob("*.lean"))
        p.locator("input[type=file]").set_input_files(files)
        expect(p.locator("#body")).to_contain_text("Review.lean")
        self.press("Assess code")
        expect(p.locator("#name")).to_have_text("Project assessment")
        p.locator("[data-view=files]").click()
        expect(p.locator(".row")).to_have_count(2)
        p.locator(".row").last.click()
        p.locator("#detail button", has_text="Review ").click()
        expect(p.locator("#reset")).to_have_text("Clear file filter")
        self.assertNotIn("Queue.lean", p.locator("#items").inner_text())

    def test_standalone_disconnected(self):
        p = self.p
        code = "\n".join(f"def x{i}:Nat:=sorry" for i in range(14))
        report = assess({"Test </script><b>inert</b>.lean": code})
        p.context.set_offline(True)
        p.set_content(page(report))
        expect(p.locator("#total")).to_have_text(str(report["score"]["overall"]))
        expect(p.locator("#start")).to_be_hidden()
        expect(p.locator("#name b")).to_have_count(0)
        self.assertIn("<b>inert</b>", p.locator("#name").inner_text())
        expect(p.locator(".row")).to_have_count(12)
        self.press("Next page")
        expect(p.locator("#showing")).to_contain_text("13–24")
        self.press("Previous page")
        self.assertFalse(self.requests)

    def test_unscored(self):
        self.p.set_content(page(assess({"Empty.lean": "theorem t : True := sorry"})))
        expect(self.p.locator("#total")).to_have_text("N/A")
        expect(self.p.locator("#items")).to_contain_text("No program units")

    def test_upload_is_atomic_and_readable_on_small_screens(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 720})
        p.goto(self.url)
        self.press("New assessment")
        picker = p.locator("input[type=file]")

        def choose(name, buffer):
            picker.set_input_files({"name": name, "mimeType": "text/plain", "buffer": buffer})

        filename = "N" * 140 + ".lean"
        choose(filename, b"def x := 2")
        expect(p.locator("#modal .hint")).to_contain_text(filename)
        dialog = p.locator("#modal")
        self.assertTrue(dialog.evaluate("m => m.scrollWidth <= m.clientWidth"))
        choose("Bad.txt", b"wrong")
        expect(p.locator(".problem")).to_contain_text("Previous selection kept")
        expect(p.locator("#modal .hint")).to_contain_text(filename)
        expect(p.locator("textarea")).to_have_value("def x := 2")
        choose("Bad.lean", b"\xff")
        expect(p.locator(".problem")).to_contain_text("UTF-8")
        self.press("Assess code")
        expect(p.locator("#name")).to_have_text(filename)
        self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), 320)

    def test_revise_project_compare_and_export(self):
        p = self.p
        p.goto(self.url)
        self.press("New assessment")
        before = {
            "Queue.lean": 'def fallback : String := "unknown"\ntheorem ProofOnly : True := by sorry',
            "Review.lean": "import Queue\n/-- Next label. -/\ndef choose (items : List String) : String :=\n  items.head!",
        }
        p.locator("input[type=file]").set_input_files(
            [
                {"name": path, "mimeType": "text/plain", "buffer": text.encode()}
                for path, text in before.items()
            ]
        )
        source = p.get_by_label("Lean source")
        chooser = p.get_by_label("Source file")
        expect(chooser).to_be_visible()
        expect(source).to_have_value(before["Queue.lean"])
        self.press("Assess code")
        expect(p.locator("#total")).to_have_text("96")
        self.press("Edit at line 4")
        expect(chooser).to_have_value("Review.lean")
        expect(source).to_have_value(before["Review.lean"])
        self.assertEqual(
            source.evaluate("t => t.value.slice(t.selectionStart,t.selectionEnd)"), "items.head!"
        )
        self.capture("revise")
        fixed = before["Review.lean"].replace("items.head!", "items.headD fallback")
        source.fill(fixed)
        chooser.select_option("Queue.lean")
        expect(source).to_have_value(before["Queue.lean"])
        chooser.select_option("Review.lean")
        expect(source).to_have_value(fixed)
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("Score +3")
        expect(p.locator(".changes")).to_contain_text("0 new · 1 retained · 1 resolved")
        self.capture("comparison")
        self.press("Review changes")
        expect(p.locator(".resolved")).to_contain_text("Review.lean:4")
        p.keyboard.press("Escape")
        p.locator("#status").select_option("new")
        expect(p.locator("#items")).to_contain_text("No matching results")
        revised = json.loads(self.download("JSON report"))
        expected = assess({**before, "Review.lean": fixed}, baseline=assess(before))
        self.assertEqual(revised, expected)
        self.press("Export")
        self.capture("export-choices")
        with p.expect_download() as transfer:
            self.press("Download 2 Lean files (.zip)")
        self.assertEqual(transfer.value.suggested_filename, "LeanWorkingCopy.zip")
        with zipfile.ZipFile(transfer.value.path()) as archive:
            self.assertEqual(archive.namelist(), ["Queue.lean", "Review.lean"])
            self.assertEqual(archive.read("Queue.lean").decode(), before["Queue.lean"])
            self.assertEqual(archive.read("Review.lean").decode(), fixed)
        offline = self.download("Interactive HTML report")
        self.assertNotIn("ProofOnly", offline)
        offline_requests = len(self.requests)
        p.context.set_offline(True)
        # A downloaded report opens in its own document. Calling set_content on
        # the app would retain its script hash in addition to the report's CSP.
        p.goto("about:blank")
        p.set_content(offline)
        expect(p.locator("#openReport")).to_be_hidden()
        expect(p.locator("#revise")).to_be_hidden()
        expect(p.locator(".changes")).to_contain_text("Score +3")
        self.press("Review changes")
        expect(p.locator(".resolved")).to_contain_text("Review.lean:4")
        p.keyboard.press("Escape")
        self.assertEqual(json.loads(self.download("JSON report")), expected)
        self.press("Export")
        expect(p.locator("#body")).not_to_contain_text("Working copy")
        self.assertEqual(len(self.requests), offline_requests)

    def test_cancel_proof_only_revision_and_reset(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 740})
        p.goto(self.url)
        expect(p.locator("#revise")).to_be_hidden()
        self.press("New assessment")
        source = p.get_by_label("Lean source")
        original = "theorem test : True := by sorry\ndef f : Nat := sorry"
        source.fill(original)
        self.press("Assess code")
        self.press("Revise code")
        source.fill("def replacement := 456")
        self.press("Cancel")
        self.press("Revise code")
        expect(source).to_have_value(original)
        source.fill(original.replace("by sorry", "by\n  trivial"))
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("Score unchanged")
        expect(p.locator(".changes")).to_contain_text("0 new · 2 retained · 0 resolved")
        self.capture("mobile-revision")
        self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), 320)
        self.press("Revise code")
        source.fill("/-- Returns two. -/\ndef f : Nat := 2")
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("2 resolved")
        self.press("Revise code")
        source.fill("/-- Returns two. -/\ndef f : Nat := sorry")
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("1 new")
        self.press("New assessment")
        expect(source).to_have_value("")
        source.fill("theorem x : True := by trivial")
        self.press("Assess code")
        expect(p.locator("#total")).to_have_text("N/A")
        expect(p.locator("#status")).to_be_hidden()
        expect(p.locator(".changes")).to_have_count(0)

    def test_mobile_target_visible_and_save_separately(self):
        p = self.p
        p.goto(self.url)
        self.press("Export")
        expect(p.locator("#body")).not_to_contain_text("Working copy")
        self.press("Close")
        for width, prefix in [(320, ""), (390, "-- example\n" * 18)]:
            with self.subTest(width=width):
                p.set_viewport_size({"width": width, "height": 790})
                self.press("New assessment")
                text = p.get_by_label("Lean source")
                content = f'{prefix}def next (items : List String) : String := let _a := "🚚"; items.head!'
                text.fill(content)
                self.press("Assess code")
                self.press(f"Edit at line {1 + prefix.count(chr(10))}")
                expect(text).to_be_focused()
                values = text.evaluate("""t => [t.value.slice(t.selectionStart,t.selectionEnd),
                    t.scrollLeft, t.clientWidth, t.scrollWidth, t.scrollTop]""")
                self.assertEqual(values[0], "items.head!")
                self.assertGreater(values[1], 0)
                self.assertGreaterEqual(values[1] + values[2], values[3] - 1)
                self.assertEqual(values[4] > 0, bool(prefix))
                self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), width)
                self.capture(f"mobile-selection-{width}")
                p.keyboard.insert_text('items.headD "private-caption"')
                fixed = content.replace("items.head!", 'items.headD "private-caption"')
                expect(text).to_have_value(fixed)
                self.press("Compare revision")
                expect(p.locator(".changes")).to_contain_text("1 resolved")
                self.assertNotIn("private-caption", self.download("JSON report"))
                self.assertNotIn("private-caption", self.download("Interactive HTML report"))
                self.press("Export")
                with p.expect_download() as transfer:
                    self.press("Download Lean file")
                self.assertEqual(transfer.value.suggested_filename, "LeanWorkingCopy.lean")
                self.assertEqual(transfer.value.path().read_bytes(), fixed.encode("utf-8"))

    def test_gate_precedes_score_and_unchanged_delta(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 805})
        p.context.set_offline(True)
        clean = assess(routes("xs.headD 0"))
        change = assess(routes("xs.head!"), baseline=clean)
        change["gate"] = gate(change, fail_on="warning")
        p.set_content(page(change))
        expect(p.locator("#total")).to_have_text("100")
        expect(p.locator("#level")).to_have_text("Gate failed")
        expect(p.locator(".changes.caution")).to_contain_text("1 new")
        expect(p.locator("#notices")).to_contain_text("1 new finding at warning or higher")
        self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), 320)
        badge = p.locator(".row .chip")
        expect(badge).to_have_text("New")
        self.assertTrue(
            badge.evaluate("""b => {
          const a = b.parentElement.getBoundingClientRect();
          const r = b.getBoundingClientRect();
          return r.width > 0 && r.left >= a.left && r.right <= a.right;
        }""")
        )
        self.capture("rounded-warning")
        self.press("How it works")
        expect(p.locator("#body")).to_contain_text("round to 100")
        p.keyboard.press("Escape")
        self.assertFalse(self.requests)

    def test_labels_and_keyboard_filters(self):
        p = self.p
        p.goto(self.url)
        metrics = p.locator(".metric")
        expect(metrics).to_have_count(6)
        for tile in metrics.all():
            name = tile.locator(".line span").inner_text()
            score = tile.locator("b").inner_text()
            self.assertEqual(tile.text_content(), f"{name} {score}")
            expect(tile).to_have_accessible_name(f"{name} {score}. Filter findings")
            tile.press("Enter")
            expect(tile).to_be_focused()
            expect(tile).to_have_attribute("aria-pressed", "true")
            expect(p.locator("#dimension")).to_have_value(name.lower())
            tile.press("Space")
            expect(tile).to_have_attribute("aria-pressed", "false")

    def test_score_status_is_a_count_or_a_decision(self):
        self.p.context.set_offline(True)
        cases = [
            ("def x : Nat := sorry", 0, "1 error"),
            ("def a (xs : List Nat) := xs.head!", 0, "1 warning"),
            ("def count : Nat := 3", 0, "1 info item"),
            ("/-- Count. -/\ndef count : Nat := 3", 0, "No findings"),
            ("theorem p : True := sorry", 0, "No program code"),
            ("theorem p : True := sorry", 80, "Gate failed"),
        ]
        for source, minimum, label in cases:
            with self.subTest(label=label):
                report = assess({"Case.lean": source})
                report["gate"] = gate(report, minimum=minimum)
                p = self.browser.new_page(viewport={"width": 390, "height": 800})
                self.addCleanup(p.close)
                p.context.set_offline(True)
                p.set_content(page(report))
                self.assertEqual(p.locator("#level").inner_text(), label)

    def test_new_warning_visible_without_a_configured_gate(self):
        p = self.p
        p.context.set_offline(True)
        clean = assess(routes("xs.headD 0"))
        change = assess(routes("xs.head!"), baseline=clean)
        p.set_content(page(change))
        expect(p.locator("#total")).to_have_text("100")
        expect(p.locator("#level")).to_have_text("1 warning")
        expect(p.locator(".changes.caution")).to_contain_text("Score unchanged")
        expect(p.locator("#notices")).not_to_contain_text("Gate failed")

    def test_dimension_toggle_preserves_search_severity_and_comparison(self):
        p = self.p
        p.context.set_offline(True)
        code = "def first (xs : List Nat) : Nat := xs.head!"
        old = assess({"First.lean": code, "Second.lean": code.replace("xs.head!", "xs.headD 0")})
        p.set_content(page(assess({"First.lean": code, "Second.lean": code}, baseline=old)))
        p.locator("#status").select_option("new")
        p.locator("#search").fill("head!")
        p.locator("#severity").select_option("warning")
        tile = p.locator('[data-dimension="correctness"]')
        for key in ("Enter", "Space"):
            tile.press(key)
            self.assertEqual(p.locator("#status").input_value(), "new")
            self.assertEqual(p.locator("#search").input_value(), "head!")
            self.assertEqual(p.locator("#severity").input_value(), "warning")
            expect(p.locator(".row")).to_have_count(1)
            expect(p.locator(".row")).to_contain_text("Second.lean")

    def test_clear_file_preserves_dimension(self):
        p = self.p
        p.context.set_offline(True)
        code = "def first (xs : List Nat) : Nat := xs.head!"
        p.set_content(page(assess({"First.lean": code, "Second.lean": code})))
        p.locator("[data-view=files]").click()
        p.locator("#detail button", has_text="Review ").click()
        p.locator('[data-dimension="correctness"]').click()
        self.assertEqual(p.locator("#reset").inner_text(), "Clear file filter")
        expect(p.locator(".row")).to_have_count(1)
        self.press("Clear file filter")
        expect(p.locator("#dimension")).to_have_value("correctness")
        expect(p.locator(".row")).to_have_count(2)
        expect(p.locator("#reset")).to_have_text("Clear filters")
