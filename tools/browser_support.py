"""Fresh local server and Chromium session for workbench and offline acceptance cases."""

import os
import shutil
import threading
import unittest
from pathlib import Path

from playwright.sync_api import expect, sync_playwright

from lean_assess.web import Handler, ReviewServer
from tools.report_fixtures import payload


class BrowserSession(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = ReviewServer(("127.0.0.1", 0), Handler)
        cls.url = f"http://127.0.0.1:{cls.server.server_port}/"
        cls.worker = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.worker.start()
        cls.pw = sync_playwright().start()
        # CI installs the browser paired with the locked Playwright version.
        bundled = os.environ.get("ASSESS_PLAYWRIGHT_CHROMIUM") == "1"
        executable = None if bundled else shutil.which("chromium")
        cls.browser = cls.pw.chromium.launch(executable_path=executable, headless=True)
        provider = "system" if executable else "Playwright"
        print(f"{cls.__name__}: {provider} Chromium {cls.browser.version}", flush=True)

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

    def open_saved_offline(self, raw):
        p = self.p
        p.goto(self.url)
        p.context.set_offline(True)
        self.requests.clear()
        self.press("Open report")
        with p.expect_file_chooser() as chooser:
            self.press("Choose JSON report")
        chooser.value.set_files(payload(raw.encode()))
        expect(p.locator("#saved")).to_be_visible()

    def capture(self, name):
        if directory := os.environ.get("ASSESS_SCREENSHOTS"):
            path = Path(directory)
            path.mkdir(parents=True, exist_ok=True)
            self.p.screenshot(path=path / (name + ".png"), full_page=True)

    def download(self, label):
        self.press("Export")
        with self.p.expect_download() as transfer:
            self.press(label)
        return transfer.value.path().read_text()
