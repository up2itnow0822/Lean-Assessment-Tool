"""Run with python -m unittest tools.browser_test after installing Playwright and Chromium."""

import json
import os
import shutil
import threading
import unittest
from pathlib import Path

from playwright.sync_api import expect, sync_playwright

from lean_assess.engine import assess
from lean_assess.web import Handler, ReviewServer, page

ROOT = Path(__file__).resolve().parents[1]


class BrowserTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = ReviewServer(("127.0.0.1", 0), Handler)
        cls.url = f"http://127.0.0.1:{cls.server.server_port}/"
        cls.worker = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.worker.start()
        cls.pw = sync_playwright().start()
        cls.browser = cls.pw.chromium.launch(
            executable_path=shutil.which("chromium"), headless=True
        )

    @classmethod
    def tearDownClass(cls):
        cls.browser.close()
        cls.pw.stop()
        cls.server.shutdown()
        cls.worker.join(5)
        cls.server.server_close()

    def setUp(self):
        self.p = self.browser.new_page(viewport={"width": 1440, "height": 1000})
        self.addCleanup(self.p.close)
        self.errors = []
        self.requests = []
        self.p.on("pageerror", lambda err: self.errors.append(str(err)))
        self.p.on("request", lambda req: self.requests.append(req.url))
        self.p.set_default_timeout(5000)

    def tearDown(self):
        self.assertFalse(self.errors)
        self.assertTrue(all(req.startswith(self.url) for req in self.requests))

    def press(self, text):
        self.p.get_by_role("button", name=text, exact=True).click()

    def capture(self, name):
        if directory := os.environ.get("ASSESS_SCREENSHOTS"):
            path = Path(directory)
            path.mkdir(parents=True, exist_ok=True)
            self.p.screenshot(path=path / (name + ".png"), full_page=True)

    def test_overview_and_accessible_navigation(self):
        p = self.p
        p.goto(self.url)
        expect(p.locator("#name")).to_have_text("Parcel.lean")
        self.capture("desktop")
        p.locator('[data-dimension="security"]').click()
        expect(p.locator(".row")).to_have_count(2)
        p.locator("#items button").nth(1).click()
        expect(p.locator("#detail")).to_contain_text("unsafeCast")
        p.locator("#detail button").click()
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
        p.locator("#detail button").click()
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
