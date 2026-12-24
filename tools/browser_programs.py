"""End-to-end checks for the declarations and files a reviewer can reach."""

import json

from playwright.sync_api import expect

from lean_assess.engine import assess
from lean_assess.web import page
from tests.test_cli import ROOT
from tools.browser_support import BrowserSession


def plan():
    return (
        "private def tune : Nat := 7\n"
        + "".join(f"def reading{i} := tune + {i}\n" for i in range(123))
        + "theorem omitted : tune = tune := rfl\n"
        + "/-- Plan the last exposure. -/\n"
        + "def total (ready : Bool) := if ready then tune else reading122\n"
        + "example : Nat := 17\n"
    )


def survey(first, end):
    return {f"Data/Site{i:03d}.lean": "def site : Nat := 1\n" for i in range(first, end)}


class ProgramTests(BrowserSession):
    def offline(self, files):
        self.p.context.set_offline(True)
        self.p.set_content(page(assess(files)))

    def select_tab(self, name):
        control = self.p.locator(f"[data-view={name}]")
        expect(control).to_have_count(1)
        control.press("Enter")

    def no_overflow(self):
        self.assertEqual(self.p.evaluate("document.documentElement.scrollWidth - innerWidth"), 0)

    def test_walkthrough_from_paste_to_repaired_program(self):
        p = self.p
        p.goto(self.url)
        files = ROOT / "docs" / "workshop"
        self.press("New assessment")
        editor = p.get_by_label("Lean source")
        editor.fill((files / "draft" / "Night.lean").read_text(encoding="utf-8"))
        self.press("Assess code")
        expect(p.locator("#total")).to_have_text("93")
        self.select_tab("programs")
        p.locator("#search").fill("preview")
        self.press("Edit at line 33")
        editor.fill((files / "reviewed" / "Night.lean").read_text(encoding="utf-8"))
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("13 resolved")
        expect(p.locator("#total")).to_have_text("100")
        self.select_tab("programs")
        p.locator("#search").fill("preview")
        expect(p.locator(".uses .edge")).to_have_count(4)
        p.locator(".uses button").filter(has_text="Night.duration").press("Enter")
        p.locator(".uses button").filter(has_text="Night.settlingSeconds").press("Enter")
        expect(p.locator("#detail h2")).to_have_text("Night.settlingSeconds")
        expect(p.locator(".callers .edge button")).to_contain_text("Night.duration")
        p.locator("#programBack").press("Enter")
        p.locator("#programBack").press("Enter")
        expect(p.locator("#search")).to_have_value("preview")
        expect(p.locator("#detail h2")).to_have_text("Night.preview")
        expect(p.locator(".uses button").filter(has_text="Night.duration")).to_be_focused()

    def test_jump_then_trace_both_ways_and_restore_the_exact_selection(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 840})
        files = {"A.lean": "def tune := 11\n", "Night.lean": plan()}
        self.offline(files)
        self.select_tab("files")
        p.locator("#search").fill("Night")
        self.press("Browse all programs")
        expect(p.locator("#showing")).to_have_text("1–12 of 126 programs")
        number = p.get_by_label("Page number", exact=True)
        for invalid in ("", "0", "1.5", "12"):
            number.fill(invalid)
            number.press("Enter")
            expect(p.locator("#showing")).to_have_text("1–12 of 126 programs")
        number.fill("11")
        number.press("Enter")
        expect(p.locator("#showing")).to_have_text("121–126 of 126 programs")
        p.locator(".row").filter(has_text="total").press("Enter")
        expect(p.locator("#detail")).to_be_focused()
        expect(p.locator("#detail")).to_contain_text("1 decision")
        expect(p.locator("#detail")).to_contain_text("Documented")
        expect(p.locator(".uses button")).to_have_count(2)
        p.locator(".uses button").filter(has_text="tune").press("Enter")
        expect(p.locator("#detail .path")).to_have_text("Night.lean:1")
        expect(p.locator("#detail")).to_be_focused()
        expect(p.locator(".callers")).to_contain_text("1–6 of 124")
        p.get_by_label("Next referenced by page").press("Enter")
        p.locator(".callers button").filter(has_text="reading11").press("Enter")
        expect(p.locator("#detail h2")).to_have_text("reading11")
        p.locator("#programBack").press("Enter")
        expect(p.locator(".callers")).to_contain_text("7–12 of 124")
        expect(p.locator(".callers button").filter(has_text="reading11")).to_be_focused()
        p.locator("#programBack").press("Enter")
        expect(p.locator("#detail h2")).to_have_text("total")
        expect(number).to_have_value("11")
        expect(p.locator("#programBack")).to_have_count(0)
        expect(p.locator("#reset")).to_have_text("Clear file filter")
        self.no_overflow()
        self.capture("programs-return")
        self.press("Return to program list")
        expect(p.locator(".row[aria-pressed=true]")).to_be_focused()
        expect(p.locator("#activePath")).to_contain_text("Night.lean")
        p.locator("#reset").press("Enter")
        expect(p.locator("#activePath")).to_be_hidden()
        expect(p.locator("#showing")).to_have_text("1–12 of 127 programs")
        self.assertFalse(self.requests)

    def test_saved_search_access_print_and_json_are_independent(self):
        p = self.p
        data = assess({"A.lean": plan(), "B.lean": "def tune := 3\n"})
        raw = json.dumps(data, indent=1, ensure_ascii=False)
        self.open_saved_offline(raw)
        self.select_tab("programs")
        search = p.locator("#search")
        search.fill("b.LEAN")
        expect(p.locator("#detail .path")).to_have_text("B.lean:1")
        search.fill("omitted")
        expect(p.locator("#showing")).to_have_text("0 results")
        search.fill("")
        visibility = p.locator("#visibility")
        visibility.select_option("unnamed")
        expect(p.locator("#detail h2")).to_have_text("<example>")
        visibility.select_option("internal")
        expect(p.locator("#detail h2")).to_have_text("tune")
        visibility.select_option("public")
        search.fill("TOTaL")
        expect(p.locator("#showing")).to_have_text("1–1 of 1 program")
        expect(p.locator("#detail .edit")).to_have_count(0)
        p.locator(".uses button").filter(has_text="tune").press("Enter")
        expect(p.locator("#detail .path")).to_have_text("A.lean:1")
        p.locator("#programBack").press("Enter")
        expect(visibility).to_have_value("public")
        expect(search).to_have_value("TOTaL")
        p.emulate_media(media="print")
        text = p.locator("body").inner_text()
        self.assertIn("Programs · 1 match · 127 in report", text)
        self.assertIn("Public · Search active", text)
        self.assertIn("reading122", text)
        self.assertIn("A.lean:127", text)
        self.assertNotIn("TOTaL", text)
        self.assertNotIn("omitted", text)
        self.no_overflow()
        self.assertTrue(p.pdf(format="A4").startswith(b"%PDF"))
        p.emulate_media(media="screen")
        self.assertEqual(self.download("JSON report"), raw)
        self.assertFalse(self.requests)

    def test_old_report_with_two_spellings_does_not_choose_one(self):
        source = "def speed := 7\ndef «speed» := 8\ndef measure := speed\n"
        report = assess({"A.lean": source})
        # An earlier scanner recorded the last of the equivalent spellings.
        file = report["files"][0]
        file["declarations"][0]["references"] = ["«speed»"]
        file["declarations"][2]["references"] = ["«speed»"]
        file["cohesion"].update(links=2, groups=1, largest_group=3)
        raw = json.dumps(report)
        self.open_saved_offline(raw)
        self.select_tab("programs")
        expect(self.p.locator(".callers")).to_contain_text("multiple declarations")
        self.p.locator("#search").fill("measure")
        expect(self.p.locator(".uses")).to_contain_text("multiple declarations")
        expect(self.p.locator(".uses button")).to_have_count(0)
        self.assertEqual(self.download("JSON report"), raw)

    def test_a_literal_quoted_dot_is_not_a_namespace_separator(self):
        source = (
            "def Region.speed := 7\ndef «Region.speed» := 8\n"
            "def observe := Region.speed\ndef literal := «Region.speed»\n"
        )
        self.offline({"A.lean": source})
        self.select_tab("programs")
        for name, target in (("observe", "Region.speed"), ("literal", "«Region.speed»")):
            self.p.locator("#search").fill(name)
            self.p.locator(".uses .edge button").press("Enter")
            expect(self.p.locator("#detail h2")).to_have_text(target)
            self.p.locator("#programBack").press("Enter")

    def test_repeated_names_are_not_navigation_targets(self):
        self.offline({"A.lean": "def tune := 1\ndef tune := 2\ndef useTune := tune\n"})
        self.select_tab("programs")
        self.p.locator("#search").fill("useTune")
        uses = self.p.locator(".uses")
        expect(uses).to_contain_text("tune")
        expect(uses).to_contain_text("multiple declarations")
        expect(uses.locator("button:visible")).to_have_count(0)
        self.p.locator("#search").fill("tune")
        expect(self.p.locator(".callers")).to_contain_text("multiple declarations")
        expect(self.p.locator(".callers button:visible")).to_have_count(0)

    def test_live_jump_uses_the_actual_line_then_replacement_clears_history(self):
        p = self.p
        p.goto(self.url)
        self.press("New assessment")
        editor = p.get_by_label("Lean source")
        editor.fill(plan())
        self.press("Assess code")
        expect(p.locator("#revise")).to_be_visible()
        self.select_tab("programs")
        p.locator("#search").fill("total")
        p.locator(".uses button").filter(has_text="reading122").press("Enter")
        self.press("Edit at line 124")
        expect(editor).to_be_focused()
        at = plan().index("def reading122")
        self.assertEqual(editor.evaluate("e=>[e.selectionStart,e.selectionEnd]"), [at, at])
        editor.fill("def camera := 37\n")
        self.press("Compare revision")
        expect(p.locator("#modal")).to_be_hidden()
        self.select_tab("programs")
        expect(p.locator("#detail h2")).to_have_text("camera")
        expect(p.locator("#programBack")).to_have_count(0)
        expect(p.locator("#search")).to_have_value("")

    def test_overlapping_scopes_keep_all_changed_paths_and_print_the_current_page(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 840})
        previous = assess(survey(0, 161))
        report = assess(survey(61, 224), baseline=previous)
        p.context.set_offline(True)
        p.set_content(page(report))
        self.select_tab("scope")
        p.get_by_label("Next scope page").press("Enter")
        expect(p.locator("#coverage summary")).to_have_count(63)
        expect(p.locator("#coverage summary").last).to_contain_text("Site223.lean")
        p.emulate_media(media="print")
        expect(p.locator("#printContext h2")).to_have_text(
            "Scope · Files · 101–163 of 163 in report"
        )
        p.emulate_media(media="screen")
        p.get_by_label("Search scope").fill("Site061")
        expect(p.locator("#coverage summary")).to_have_count(1)
        self.press("Review changes")
        for key, label in [("missing_files", "missing files"), ("added_files", "added files")]:
            expected = report["comparison"][key]
            section = p.locator(f"#{key}")
            actual = []
            for i in range(0, len(expected), 25):
                if i:
                    p.get_by_label(f"Next {label} page").press("Enter")
                actual.extend(section.locator("p.mono").all_text_contents())
            self.assertEqual(actual, expected)
            self.no_overflow()
            query = p.get_by_label(f"Search {label}")
            query.fill(expected[0])
            expect(section.locator("p.mono")).to_have_text(expected[0])
            query.fill("NoSuchPath")
            expect(section).to_contain_text("No matching file")
            query.fill("")
            expect(section.locator("p.mono")).to_have_count(25)
        self.assertFalse(self.requests)
