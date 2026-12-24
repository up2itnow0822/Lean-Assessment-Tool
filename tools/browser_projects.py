"""Exercise real directory selections, local filtering, repairs and archive round trips."""

import json
import tempfile
import unicodedata
import zipfile
from pathlib import Path

from playwright.sync_api import expect

from lean_assess.engine import assess
from tools.browser_support import BrowserSession

PROGRAMS = {
    "East/Basic.lean": "namespace East\n/-- First number. -/\ndef fee : Nat := sorry\nend East\n",
    "West/Basic.lean": "namespace West\n/-- Second number. -/\ndef fee : Nat := 5\nend West\n",
    "App.lean": (
        "import East.Basic\nimport West.Basic\n"
        "/-- Combined charge. -/\ndef charge : Nat := East.fee + West.fee\n"
        "theorem proofMarker : charge = charge := by rfl\n"
    ),
}
SKIPPED = [
    ".git/Skip.lean",
    ".lake/packages/Data.lean",
    "West/.private/Notes.lean",
    "East/.secret.lean",
    "West/node_modules/Extra.lean",
    "East/__pycache__/Build.lean",
    "Settings.toml",
    "note.md",
]


class FolderReviews(BrowserSession):
    def setUp(self):
        super().setUp()
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.sent = []
        self.p.on("request", self.request)
        self.p.goto(self.url)
        self.press("New assessment")

    def request(self, request):
        if request.method == "POST":
            self.sent.append(request.post_data_json)

    def project(self, name, files):
        folder = self.directory / name
        for path, data in files.items():
            item = folder / path
            item.parent.mkdir(parents=True, exist_ok=True)
            item.write_bytes(data.encode() if isinstance(data, str) else data)
        return folder

    def select(self, folder):
        with self.p.expect_file_chooser() as chooser:
            self.press("Choose project folder")
        chooser.value.set_files(folder)

    def review(self, action="Assess code"):
        with self.p.expect_response(lambda r: r.url.endswith("/assess")) as done:
            self.press(action)
        self.assertEqual(done.value.status, 200)
        expect(self.p.locator("#modal")).to_be_hidden()
        return done.value.json()

    def compare_zip(self, files):
        self.press("Export")
        count = len(files)
        label = "1 Lean file" if count == 1 else f"{count} Lean files"
        with self.p.expect_download() as received:
            self.press(f"Download {label} (.zip)")
        with zipfile.ZipFile(received.value.path()) as z:
            self.assertEqual(z.namelist(), sorted(files))
            self.assertEqual({n: z.read(n).decode() for n in z.namelist()}, files)
        expect(self.p.locator("#modal")).to_be_hidden()

    def test_review_repair_and_export_nested_modules(self):
        p = self.p
        folder = self.project("Private folder name", PROGRAMS | dict.fromkeys(SKIPPED, b"\xff"))
        p.evaluate("""() => {
          const read = File.prototype.arrayBuffer;
          window.opened = [];
          File.prototype.arrayBuffer = function() {
            window.opened.push(this.webkitRelativePath);
            return read.call(this);
          };
        }""")
        self.capture("choose-project")
        self.select(folder)
        badge = p.locator("#modal [role=status]")
        expect(badge).to_contain_text("3 files")
        expect(badge).to_contain_text("Folder paths kept")
        self.assertEqual(
            p.evaluate("window.opened"), [folder.name + "/" + n for n in sorted(PROGRAMS)]
        )
        self.assertEqual(p.locator("#modal option").all_text_contents(), sorted(PROGRAMS))
        self.assertNotIn(folder.name, p.locator("#modal").inner_text())
        self.assertEqual(self.sent, [])
        self.capture("project-files")
        before = self.review()
        self.assertEqual(before, assess(PROGRAMS))
        self.assertEqual(before["modules"]["local_edges"], 2)
        self.assertEqual(before["summary"]["proofs_excluded"], 1)
        self.assertEqual(self.sent, [{"project": True, "files": PROGRAMS}])
        self.press("Edit at line 3")
        expect(p.get_by_label("Source file")).to_have_value("East/Basic.lean")
        code = p.get_by_label("Lean source")
        self.assertEqual(
            code.evaluate("e=>e.value.slice(e.selectionStart,e.selectionEnd)"), "sorry"
        )
        p.keyboard.insert_text("7")
        self.capture("project-repair")
        after = self.review("Compare revision")
        good = PROGRAMS | {"East/Basic.lean": PROGRAMS["East/Basic.lean"].replace("sorry", "7")}
        self.assertEqual(after, assess(good, baseline=before))
        self.assertEqual(after["comparison"]["resolved"], 1)
        self.assertEqual(json.loads(self.download("JSON report")), after)
        html = self.download("Interactive HTML report")
        self.assertEqual(
            json.loads(html.split('id="boot">')[1].split("</script>")[0])["report"], after
        )
        self.assertNotIn("proofMarker", html)
        self.compare_zip(good)
        self.assertEqual([set(row["files"]) for row in self.sent], [set(PROGRAMS)] * 4)
        self.assertNotIn(folder.name, json.dumps(self.sent))
        self.assertTrue(all(row["project"] for row in self.sent))
        self.assertEqual((folder / "East/Basic.lean").read_text(), PROGRAMS["East/Basic.lean"])

    def test_narrow_single_file_and_rejected_replacements(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 760})
        self.capture("project-choice-small")
        name = "Library/" + "Δ" * 96 + ".lean"
        self.select(self.project("Input", {name: "def value := 3"}))
        field = p.get_by_label("Lean source")
        expect(field).to_have_value("def value := 3")
        field.fill("def value := 5")
        self.capture("project-selected-small")
        self.assertTrue(p.locator("#modal").evaluate("d=>d.scrollWidth<=d.clientWidth"))
        for files, expected in [
            ({"A.lean": "def x := 1", "a.lean": "def y := 2"}, "overlap"),
            ({"Μαΐου.lean": "a", "Μαΐου".upper() + ".lean": "b"}, "overlap"),
            ({"ᾷ/X.lean": "a", "ᾷ".title() + "/Y.lean": "b"}, "overlap"),
            ({"LPT²/Example.lean": "def x := 0"}, "portable"),
            ({"Doc.txt": b"\xff", "node_modules/Extra.lean": b"\xff"}, "No .lean files"),
            ({"Bad.lean": b"\xff"}, "UTF-8"),
            ({f"Data/F{n}.lean": "def y := 2" for n in range(101)}, "100 Lean files"),
            ({"A.lean": b" " * 2097153}, "2 MiB"),
            ({"Quoted.lean": b'"' * 1048576}, "2 MiB"),
        ]:
            self.select(self.project("Batch" + str(len(list(self.directory.iterdir()))), files))
            message = p.locator("#modal [role=alert]")
            expect(message).to_contain_text(expected)
            expect(message).to_contain_text("Previous selection kept")
            expect(field).to_have_value("def value := 5")
        self.assertFalse(self.sent)
        self.assertEqual(self.review()["files"][0]["path"], name)
        self.compare_zip({name: "def value := 5"})
        self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), 320)

    def test_flat_upload_paste_and_cancellation(self):
        p = self.p
        field = p.get_by_label("Lean source")
        self.select(self.project("Mixed", {"A/Data.lean": "def memo := 5"}))
        expect(field).to_have_value("def memo := 5")
        with p.expect_file_chooser():
            self.press("Choose project folder")
        p.locator("#modal input[type=file]").dispatch_event("cancel")
        expect(field).to_have_value("def memo := 5")
        with p.expect_file_chooser() as selected:
            self.press("Choose or drop .lean files")
        selected.value.set_files(
            {"name": "Flat.lean", "mimeType": "text/plain", "buffer": b"def y := 2"}
        )
        expect(field).to_have_value("def y := 2")
        self.assertEqual(self.review()["files"][0]["path"], "Flat.lean")
        self.assertNotIn("project", self.sent[-1])
        self.assertEqual(self.download("Download Lean file"), "def y := 2")
        self.press("New assessment")
        self.select(self.directory / "Mixed")
        expect(field).to_have_value("def memo := 5")
        self.press("Clear")
        field.fill("def value := 8")
        self.assertEqual(self.review()["files"][0]["path"], "Input.lean")
        self.assertNotIn("project", self.sent[-1])

    def test_move_between_open_files(self):
        original = {"A.lean": "def fee : Nat := sorry", "B.lean": "def tax : Nat := 1"}
        self.select(self.project("Input", original))
        field = self.p.get_by_label("Lean source")
        expect(field).to_have_value(original["A.lean"])
        first = self.review()
        self.press("Edit at line 1")
        field.fill("-- moved")
        self.p.get_by_label("Source file").select_option("B.lean")
        code = original["B.lean"] + "\n" + original["A.lean"]
        field.fill(code)
        second = self.review("Compare revision")
        expected = assess({"A.lean": "-- moved", "B.lean": code}, baseline=first)
        self.assertEqual(second, expected)
        expect(self.p.locator("#detail")).to_contain_text("A.lean:1")
        self.press("Review changes")
        self.p.locator(".moves button").first.press("Enter")
        self.press("Edit at line 2")
        expect(field).to_have_value(code)
        self.assertEqual(
            field.evaluate("t=>t.value.slice(t.selectionStart,t.selectionEnd)"), "sorry"
        )
        self.p.keyboard.insert_text("42")
        final = self.review("Compare revision")
        self.assertNotIn("possible_moves", final["comparison"])
        self.assertEqual(final["comparison"]["resolved"], 1)
        self.assertEqual(final["score"]["severity"]["error"], 0)

    def test_empty_file_bom_and_line_endings(self):
        data = {
            "Empty.lean": "",
            "Lib/Model.lean": "\ufeffdef token : Nat := sorry\r\n",
            "Lib/Preview.lean": "\ufeffexample : True := by trivial\r\n",
        }
        self.select(self.project("Mixed", data))
        expect(self.p.locator("#modal [role=status]")).to_contain_text("3 files")
        self.assertEqual(self.review(), assess(data))
        self.compare_zip(data)
        self.press("Edit at line 1")
        self.assertEqual(
            self.p.get_by_label("Lean source").evaluate(
                "t => t.value.slice(t.selectionStart,t.selectionEnd)"
            ),
            "sorry",
        )
        self.p.keyboard.insert_text("2")
        result = self.review("Compare revision")
        self.assertEqual(result["comparison"]["resolved"], 1)
        data["Lib/Model.lean"] = "\ufeffdef token : Nat := 2\n"
        self.compare_zip(data)

    def test_delayed_read_cannot_restore_cleared_or_replaced_input(self):
        p = self.p
        p.evaluate("""() => {
          const read = File.prototype.arrayBuffer;
          File.prototype.arrayBuffer = function () {
            if (this.name !== "Slow.lean") return read.call(this);
            return new Promise(resolve => {
              window.finishRead = async () => {
                window.finishRead = null;
                resolve(await read.call(this));
                await new Promise(requestAnimationFrame);
              };
            });
          };
        }""")
        old = self.project("Old", {"Sub/Slow.lean": "def old := 1"})
        fresh = self.project("New", {"Sub/Fresh.lean": "def fresh := 2"})
        code = p.get_by_label("Lean source")
        for clear in (True, False):
            self.select(old)
            p.wait_for_function("() => Boolean(window.finishRead)")
            if clear:
                self.press("Clear")
                code.fill("def fresh := 2")
            else:
                self.select(fresh)
                expect(p.locator("#modal [role=status]")).to_contain_text("Sub/Fresh.lean")
            p.evaluate("() => window.finishRead()")
            expect(code).to_have_value("def fresh := 2")
        self.assertFalse(self.sent)
        self.assertEqual(self.review()["files"][0]["path"], "Sub/Fresh.lean")

    def test_edit_at_mixed_line_breaks(self):
        source = "/-- Pick a fee. -/\r\ndef fee : Nat :=\r  sorry\r\n"
        name = "Shipment/Fee.lean"
        self.select(self.project("Mixed", {name: "\ufeff" + source}))
        expect(self.p.locator("#modal [role=status]")).to_contain_text(name)
        report = self.review()
        self.assertEqual(report, assess({name: source}))
        (finding,) = report["findings"]
        self.assertEqual((finding["rule"], finding["line"], finding["column"]), ("COR001", 2, 20))
        self.press("Edit at line 2")
        code = self.p.get_by_label("Lean source")
        self.assertEqual(
            code.evaluate("t=>t.value.slice(t.selectionStart,t.selectionEnd)"), "sorry"
        )
        self.p.keyboard.insert_text("7")
        after = self.review("Compare revision")
        self.assertEqual(after["comparison"]["resolved"], 1)
        self.compare_zip(
            {
                name: "\ufeff"
                + source.replace("\r\n", "\n").replace("\r", "\n").replace("sorry", "7")
            }
        )

    def test_unknown_server_characters_preserve_drafts_before_submission(self):
        # The browser can have a newer Unicode version than the server.
        unsupported = [char for char in "Ɤ🫩🪏\ufdd0" if unicodedata.category(char) == "Cn"]
        choices = [
            self.project(f"Foreign{i}", {f"Letters/{c}.lean": "def value := 1"})
            for i, c in enumerate(unsupported)
        ]
        code = self.p.get_by_label("Lean source")
        error = self.p.locator("#modal [role=alert]")
        draft = "def pending : Nat := 11"
        code.fill(draft)
        self.select(choices[0])
        expect(error).to_contain_text("Unicode")
        expect(code).to_have_value(draft)
        sources = {"Left/Basic.lean": "def left := 0", "Right/Basic.lean": "def right := 2"}
        self.select(self.project("Existing", sources))
        chooser = self.p.get_by_label("Source file", exact=True)
        chooser.select_option("Right/Basic.lean")
        code.fill(draft)
        for choice in choices:
            self.select(choice)
            expect(error).to_contain_text("Previous selection kept")
            expect(chooser).to_have_value("Right/Basic.lean")
            expect(code).to_have_value(draft)
        self.assertFalse(self.sent)
        self.assertEqual(self.review(), assess(sources | {"Right/Basic.lean": draft}))

    def test_browser_without_directory_picker(self):
        p = self.p
        p.add_init_script("delete HTMLInputElement.prototype.webkitdirectory")
        p.reload()
        self.press("New assessment")
        expect(p.get_by_role("button", name="Choose project folder")).to_have_count(0)
        expect(p.get_by_role("button", name="Choose or drop .lean files")).to_be_enabled()
        p.get_by_label("Lean source").fill("def amount := 7")
        self.assertEqual(self.review()["summary"]["units"], 1)
