"""Exercise the real v1 JSON reader in Chromium with the workbench offline."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory

from playwright.sync_api import FilePayload, expect

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.rules import DIMENSIONS
from lean_assess.scoring import gate
from tests.test_cli import cli
from tests.test_decisions import routes
from tools.browser_support import BrowserSession


def payload(data: bytes, name="saved.json") -> FilePayload:
    return {"name": name, "mimeType": "application/json", "buffer": data}


def encoded(report: dict) -> bytes:
    return json.dumps(report, ensure_ascii=True, indent=1).encode()


class SavedReportTests(BrowserSession):
    def setUp(self):
        super().setUp()
        self.p.goto(self.url)
        expect(self.p.locator("#openReport")).to_be_visible()
        self.file = self.p.locator("input[type=file]")
        self.p.context.set_offline(True)
        self.requests.clear()

    def open_report(self, raw):
        self.p.locator("#openReport").press("Enter")
        with self.p.expect_file_chooser() as choice:
            self.p.locator(".picker").press("Enter")
        self.assertFalse(choice.value.is_multiple())
        choice.value.set_files(payload(raw, "assessment.JSON"))
        expect(self.p.locator("#modal")).to_be_hidden()
        expect(self.p.locator("#saved")).to_be_visible()
        expect(self.p.locator("#name")).to_be_focused()
        expect(self.p.locator("#revise:visible, #sample:visible")).to_have_count(0)
        self.assertEqual(self.requests, [])

    def test_saved_compiler_comparison_is_read_only(self):
        p = self.p
        args = ["-", "-f", "json", "--trusted-lean", "--fail-on", "error"]
        program = "def count : Nat := sorry\ntheorem unchanged : True := by trivial\n"
        first = cli(*args, text=program + "def countOld : Nat := sorry\n")
        self.assertEqual(first.returncode, 1, first.stderr)
        with TemporaryDirectory() as directory:
            before = Path(directory) / "before.json"
            before.write_text(first.stdout, encoding="utf-8")
            result = cli(*args, "--baseline", str(before), text=program)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertGreater(report["comparison"]["resolved"], 0)
        raw = b"\xef\xbb\xbf" + result.stdout.replace("\n", "\r\n").encode()
        self.open_report(raw)
        expect(p.locator("#mode")).to_have_text("Saved compiler review")
        expect(p.locator("#boundary")).to_contain_text("1 proof excluded")
        expect(p.locator("#level")).to_contain_text("error")
        expect(p.locator("#notices")).to_contain_text("0 new")
        expect(p.locator("#items")).to_contain_text("COR001")
        self.press("Review changes")
        expect(p.locator(".resolved").first).to_contain_text("COR001")
        p.keyboard.press("Escape")
        p.locator("#status").select_option("new")
        expect(p.locator("#items")).to_contain_text("No matching results")
        self.press("Scoring")
        expect(p.locator("#modal")).to_contain_text("Fail on new findings at error")
        p.keyboard.press("Escape")
        self.press("Export")
        for label in ("Download Lean file", "Interactive HTML report", "Working copy"):
            expect(p.locator("#body")).not_to_contain_text(label)
        with p.expect_download() as transfer:
            self.press("JSON report")
        self.assertEqual(transfer.value.path().read_bytes(), raw)
        self.assertEqual(self.requests, [])

    def test_long_paths_keep_same_line_locations_visible(self):
        name = "Course/" + "Collection" * 8 + "/Readings.lean"
        source = "\n" * 125 + "#guard false #guard false"
        with TemporaryDirectory() as directory:
            path = Path(directory, name)
            path.parent.mkdir(parents=True)
            path.write_text(source, encoding="utf-8")
            result = cli(str(path), "--project-root", directory, "-f", "json", "--trusted-lean")
            self.assertEqual(result.returncode, 0, result.stderr)
        self.open_report(result.stdout.encode())
        p = self.p
        for width in (320, 375, 850, 1366):
            p.set_viewport_size({"width": width, "height": 780})
            for i, column in enumerate((1, 14)):
                row = p.locator("#items button").nth(i)
                position = f":126:{column}"
                expect(row.locator(".coordinates")).to_have_text(position)
                self.assertTrue(
                    row.locator(".coordinates").evaluate(
                        """e => {
                            const rect = e.getBoundingClientRect();
                            const parent = e.parentElement.getBoundingClientRect();
                            return rect.width > 0 && rect.left >= parent.left - 1 &&
                              rect.right <= parent.right + 1 && rect.right <= innerWidth;
                        }"""
                    )
                )
                row.click()
                expect(p.locator("#detail code.path")).to_have_text(name + position)
            self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), width)
        self.assertEqual(self.requests, [])

    def test_local_recursion_notice_and_consistency(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 780})
        source = "#guard let rec flipBit (b : Bool) : Bool := !b; flipBit true"
        result = cli("-", "-f", "json", "--trusted-lean", text=source)
        self.assertEqual(result.returncode, 0, result.stderr)
        raw = result.stdout.encode()
        self.open_report(raw)
        expect(p.locator("#total")).to_have_text("N/A")
        expect(p.locator("#level")).to_contain_text("unconfirmed")
        expect(p.locator("#notices")).to_contain_text("Move the helper to a separate def")
        self.press("See locations in Scope")
        expect(p.locator("#coverage details[open]")).to_contain_text("unconfirmed at 1:1")
        self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), 320)
        self.press("Export")
        with p.expect_download() as transfer:
            self.press("JSON report")
        self.assertEqual(transfer.value.path().read_bytes(), raw)
        self.press("Open report")
        for field in ("unconfirmed_checks", "checks"):
            bad = json.loads(raw)
            bad["summary"][field] = 2
            self.file.set_input_files(payload(encoded(bad)))
            expect(p.get_by_role("alert")).to_contain_text("disagree")
            expect(p.locator(".picker")).to_be_focused()
        p.keyboard.press("Escape")
        self.assertEqual(self.requests, [])

    def test_same_check_cannot_have_two_failure_observations(self):
        result = cli("-", "-f", "json", "--trusted-lean", text="#guard false\n#guard false")
        report = json.loads(result.stdout)
        self.open_report(result.stdout.encode())
        expect(self.p.locator("#level")).to_have_text("2 errors")
        report["findings"][1]["line"] = 1
        self.press("Open report")
        self.file.set_input_files(payload(encoded(report)))
        expect(self.p.get_by_role("alert")).to_contain_text("disagree")

    def test_check_scope_and_errors_without_program_declarations(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 780})
        program = '#guard "ROOM-ONLY-4378" == "ready"\n#guard true\n'
        self.open_report(encoded(assess({"Input.lean": program})))
        expect(p.locator("#boundary")).to_contain_text("2 #guard checks. Checks were not run.")
        expect(p.locator("#level")).to_have_text("Checks only")
        result = cli("-", "-f", "json", "--trusted-lean", text=program)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("ROOM-ONLY-4378", result.stdout)
        self.open_report(result.stdout.encode())
        expect(p.locator("#total")).to_have_text("N/A")
        expect(p.locator("#level")).to_have_text("1 error")
        expect(p.locator("#boundary")).to_contain_text("2 #guard checks. Only reported failures")
        expect(p.locator("#items")).to_contain_text("Lean assertion failed")
        self.assertEqual(self.download("JSON report"), result.stdout)
        self.press("Scope")
        expect(p.locator("#coverage details")).to_contain_text("2 #guard checks")
        self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), 320)
        self.assertEqual(self.requests, [])

    def test_saved_gates_and_legacy_fields_on_mobile(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 780})
        previous = assess(routes("xs.headD 0"))
        report = assess(routes("xs.head!"), baseline=previous)
        report["gate"] = gate(report, fail_on="warning", thresholds={"clarity": 90})
        report["version"] = "1.0.0"
        for key in ("resolved_findings", "added_files", "missing_files", "out_of_scope"):
            report["comparison"].pop(key)
        for key in ("source_root_hints", "unmatched_source_roots", "ambiguous_imports"):
            report["modules"].pop(key, None)
        report["policy"].pop("source_roots", None)
        self.open_report(encoded(report))
        expect(p.locator("#total")).to_have_text("100")
        expect(p.locator("#level")).to_have_text("Gate failed")
        expect(p.locator(".saved-note")).to_contain_text("1.0.0")
        expect(p.locator(".changes")).to_contain_text("1 new")
        self.assertLessEqual(p.evaluate("document.documentElement.scrollWidth"), 320)
        self.capture("read-only-mobile")
        self.press("Scoring")
        expect(p.locator("#body")).to_contain_text("Clarity 90")
        self.press("Close")
        self.press("View rule COR003")
        expect(p.locator("#body")).to_contain_text("saved report used 1.0.0")
        self.press("Close")
        self.press("Scope")
        expect(p.locator("#coverage")).to_contain_text("Route.lean")
        proof = assess({"証.lean": "theorem h : True := by sorry"})
        proof["gate"] = gate(proof, minimum=1)
        self.open_report(encoded(proof))
        expect(p.locator("#total")).to_have_text("N/A")
        expect(p.locator("#level")).to_have_text("Gate failed")
        expect(p.locator("#notices")).to_contain_text("unscored")
        expect(p.locator("#coverage")).to_be_empty()
        self.assertEqual(self.requests, [])

    def test_native_cancellation_and_failure_keep_working_copy(self):
        p = self.p
        p.context.set_offline(False)
        self.press("New assessment")
        source = "def priority : Nat := sorry\n"
        p.locator("textarea").fill(source)
        self.press("Assess code")
        expect(p.locator("#name")).to_have_text("Input.lean")
        p.locator("#search").fill("COR001")
        p.context.set_offline(True)
        self.requests.clear()
        self.press("Open report")
        expect(p.locator(".edit-note")).to_contain_text("working copy")
        with p.expect_file_chooser() as chooser:
            self.press("Choose JSON report")
        chooser.value.set_files([])
        expect(p.locator("#modal")).to_be_visible()
        self.file.set_input_files(payload(b"["))
        expect(p.get_by_role("alert")).to_contain_text("Current review kept")
        p.keyboard.press("Escape")
        expect(p.locator("#search")).to_have_value("COR001")
        self.assertEqual(self.download("Download Lean file"), source)
        self.press("Revise code")
        expect(p.locator("textarea")).to_have_value(source)
        self.press("Cancel")
        self.open_report(encoded(assess({"New.lean": "def x : Nat := 4"})))
        expect(p.locator("#search")).to_have_value("")
        expect(p.locator("#detail button.edit")).to_have_count(0)
        p.context.set_offline(False)
        self.press("New assessment")
        p.locator("textarea").fill(source)
        self.press("Assess code")
        expect(p.locator("#saved")).to_be_hidden()
        expect(p.locator("#revise")).to_be_visible()
        self.assertEqual(self.download("Download Lean file"), source)

    def test_untrusted_text_and_invalid_inputs(self):
        p = self.p
        record = assess({"Parcel.lean": "def x : Nat := sorry"})
        marker = '</script><em id="report-markup">"a:b"</em>'
        record["findings"][0]["message"] = marker
        self.open_report(encoded(record))
        expect(p.locator("#detail")).to_contain_text(marker)
        expect(p.locator("#report-markup")).to_have_count(0)
        self.press("Open report")
        for data, cause in invalid_files(record):
            with self.subTest(reason=cause):
                self.file.set_input_files(data)
                expect(p.get_by_role("alert")).to_contain_text(cause)
                expect(p.locator(".picker")).to_be_focused()
        self.capture("saved-rejected")
        p.keyboard.press("Escape")
        expect(p.locator("#detail")).to_contain_text(marker)
        self.assertEqual(self.download("JSON report").encode(), encoded(record))
        self.assertEqual(self.requests, [])

    def test_cross_checks_keep_current_code_and_filters(self):
        p = self.p
        p.context.set_offline(False)
        self.press("New assessment")
        source = "def current : Nat := sorry"
        p.locator("textarea").fill(source)
        self.press("Assess code")
        expect(p.locator("#name")).to_have_text("Input.lean")
        p.locator("#search").fill("COR001")
        p.context.set_offline(True)
        self.requests.clear()
        old = {
            "A.lean": "\ndef one : Nat := sorry\ndef two : Nat := one",
            "B.lean": "def three : Nat := sorry",
        }
        revised = assess(
            {**old, "A.lean": old["A.lean"].replace("sorry", "1")}, baseline=assess(old)
        )
        self.assertEqual(revised["score"]["overall"], 69)
        self.assertEqual(revised["comparison"]["resolved"], 1)
        self.press("Open report")
        for field, change in inconsistent_records(revised):
            with self.subTest(field=field):
                self.file.set_input_files(payload(encoded(change)))
                expect(p.get_by_role("alert")).to_contain_text("disagree")
                expect(p.locator(".picker")).to_be_focused()
                expect(p.locator("#revise")).to_be_visible()
                expect(p.locator("#name")).to_have_text("Input.lean")
                expect(p.locator("#search")).to_have_value("COR001")
        p.keyboard.press("Escape")
        self.assertEqual(self.download("Download Lean file"), source)
        self.open_report(encoded(revised))
        expect(p.locator(".changes")).to_contain_text("4 retained · 1 resolved")

    def test_resolved_earlier_paths_and_real_cycles(self):
        p = self.p
        files = {
            "src/A.lean": "import B\ndef a : Nat := 0",
            "src/B.lean": "import A\ndef b := [3].head!",
            "src/C.lean": "import C\ndef c := 2",
        }
        policy = Policy(source_roots=("src", "unused"))
        previous = assess(
            {"src/A.lean": "def a : Nat := sorry", "src/Removed.lean": "def x := sorry"}, policy
        )
        report = assess(files, policy, previous)
        self.assertEqual(len(report["modules"]["cycle_groups"]), 2)
        self.assertIsNone(report["comparison"]["score_delta"])
        self.assertGreater(report["comparison"]["out_of_scope"], 0)
        self.open_report(encoded(report))
        self.press("Review paths")
        expect(p.locator("#module-paths")).to_be_focused()
        expect(p.locator("#module-paths")).to_contain_text("unused")
        self.press("Review changes")
        expect(p.locator("#body")).to_contain_text("src/Removed.lean")
        expect(p.locator("#body")).to_contain_text("src/B.lean")
        expect(p.locator(".resolved").first).to_contain_text("src/A.lean")
        self.press("Close")
        self.assertEqual(json.loads(self.download("JSON report")), report)
        self.assertEqual(self.requests, [])

    def test_custom_weights_round_to_even_and_keep_the_gate(self):
        # Four clarity penalty points divided over 16 total weight points.
        # The exact means are 99.5, 98.5 and 97.5.
        for weight, expected in ((2, 100), (6, 98), (10, 98)):
            with self.subTest(weight=weight):
                weights: dict[str, int] = dict.fromkeys(DIMENSIONS, 1)
                weights.update(clarity=weight, cohesion=12 - weight)
                report = assess({"Seats.lean": "def seats : Nat := 4"}, Policy(weights=weights))
                report["gate"] = gate(report, minimum=100, thresholds={"clarity": 97})
                self.assertEqual(report["score"]["overall"], expected)
                raw = json.dumps(report, sort_keys=True).encode()
                self.open_report(raw)
                expect(self.p.locator("#total")).to_have_text(str(expected))
                expect(self.p.locator("#level")).to_have_text("Gate failed")
                self.press("Scoring")
                expect(self.p.locator("#body")).to_contain_text(f"Weight {weight} · Penalty 4")
                self.press("Close")
                self.assertEqual(self.download("JSON report").encode(), raw)
        self.assertEqual(self.requests, [])

    def test_oversize_and_abandoned_read(self):
        p = self.p
        self.press("Open report")
        with TemporaryDirectory() as temp:
            path = Path(temp) / "large.json"
            with path.open("wb") as out:
                out.truncate(64 * 1024 * 1024 + 1)
            self.file.set_input_files(path)
            expect(p.get_by_role("alert")).to_contain_text("64 MiB")
        # Dispatch a native File and close the dialog before arrayBuffer resolves.
        raw = encoded(assess({"Other.lean": "def n : Nat := 1"})).decode()
        self.file.evaluate(
            """(input, text) => {
              const transfer = new DataTransfer();
              transfer.items.add(new File([text], "new.json"));
              input.files = transfer.files;
              input.dispatchEvent(new Event("change"));
              document.getElementById("close").click();
              document.getElementById("openReport").click();
            }""",
            raw,
        )
        expect(p.locator("#modal")).to_be_visible()
        expect(p.locator("#name")).to_have_text("Parcel.lean")
        p.keyboard.press("Escape")
        self.open_report(raw.encode())
        expect(p.locator("#name")).to_have_text("Other.lean")
        self.assertEqual(self.requests, [])


def invalid_files(record):
    raw = encoded(record)
    yield payload(raw, "same.lean"), ".json file"
    yield payload(b"\xff"), "UTF-8"
    yield payload(b'{ "a":'), "not valid JSON"
    yield payload(b"[" * 17 + b"]" * 17), "too complex"
    yield payload(b'{"schema":"unknown"}'), "Unknown report"
    yield payload(b'{"__proto__":{},' + raw[1:]), "Unsupported report fields"
    yield payload(b'{"vers\\u0069on":"1.1.0",' + raw[1:]), "Duplicate fields"
    for field, value, reason in (
        ("version", "2.0.0", "unmodified"),
        ("files.0.path", "\u202eevil.lean", "hidden controls"),
        ("findings.0.path", "Ghost.lean", "disagree"),
        ("findings.0.column", 0, "unmodified"),
        ("findings.0.severity", "other", "unmodified"),
        ("findings.0.evidence", "compiler", "disagree"),
        ("files.0.compiler.version", "4.38", "disagree"),
        ("files.0.proof_ranges", [[1]], "unmodified"),
        ("score.overall", 101, "unmodified"),
        ("score.dimensions.clarity", None, "disagree"),
        ("summary.files", 2, "disagree"),
        ("summary.checks", 1, "disagree"),
        ("files.0.checks", 1, "disagree"),
        ("findings.0.rule", "COR011", "disagree"),
        ("policy.weights.security", False, "unmodified"),
        ("gate.fail_on", "error", "disagree"),
    ):
        yield payload(encoded(changed(record, field, value))), reason


def inconsistent_records(revised):
    for field, value in (
        ("files.0.declarations.0.end_line", 1),
        ("files.0.declarations.1.references", ["Missing"]),
        ("files.0.cohesion.groups", 2),
        ("files.0.cohesion.largest_group", 1),
        ("files.1.score.penalties.correctness", 1),
        ("score.overall", 58),
        ("score.dimensions.correctness", 99),
        ("score.divisor", 2),
        ("modules.cycle_groups", [["Absent.lean"]]),
        ("modules.cycle_groups", [["A.lean"]]),
        ("modules.unmatched_source_roots", ["unused"]),
        ("comparison.score_delta", 75),
        ("comparison.score_delta", -42),
        ("comparison.resolved_findings.0.path", "Absent.lean"),
    ):
        yield field, changed(revised, field, value)
    for path in ("A.lean", "B.lean"):
        item = changed(revised, "comparison.added_files", [path])
        item["comparison"]["score_delta"] = None
        yield "retained on added file", item
    # Only a resolved finding is left on the newly claimed path.
    item = changed(revised, "comparison.added_files", ["A.lean"])
    item["comparison"]["score_delta"] = None
    for d in item["findings"]:
        if d["path"] == "A.lean":
            d["state"] = "new"
            item["comparison"]["new"] += 1
            item["comparison"]["retained"] -= 1
    yield "resolved on added file", item


def changed(record, field, value):
    copy = json.loads(encoded(record))
    parts = field.split(".")
    item = copy
    for part in parts[:-1]:
        item = item[int(part) if part.isdigit() else part]
    item[parts[-1]] = value
    return copy
