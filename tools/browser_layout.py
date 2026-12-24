"""Open self-contained assessments with project directories at narrow and wide sizes."""

import json

from playwright.sync_api import expect

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.web import page
from tests.test_assertions import evaluate
from tests.test_guard_evidence import LOCAL
from tests.test_module_header import DATA, PROOF, STUDY
from tests.test_source_roots import EXAMPLE, MODEL, ROOTS, USES
from tools.browser_support import BrowserSession


class LayoutReports(BrowserSession):
    def open_report(self, report, title="Project assessment"):
        self.p.context.set_offline(True)
        self.p.set_content(page(report))
        expect(self.p.locator("#start")).to_be_hidden()
        expect(self.p.locator("#name")).to_have_text(title)

    def test_notice_does_not_displace_a_finding_count(self):
        warning = "/-- Read the first value. -/\ndef pick (xs : List Nat) : Nat := xs.head!\n"
        for code, status in [(warning, "1 warning"), ("def pick : Nat := 1\n", "1 info item")]:
            with self.subTest(status=status):
                report = evaluate(code + LOCAL)
                self.open_report(report, "Readings.lean")
                expect(self.p.locator("#level")).to_have_text(status)
                expect(self.p.locator("#notices")).to_contain_text("Evaluation unconfirmed")
                self.p.goto("about:blank")

    def test_module_metadata_cannot_change_active_program_files(self):
        p = self.p
        p.set_viewport_size({"width": 320, "height": 860})
        p.goto(self.url)
        self.press("New assessment")
        files = {
            "Study.lean": STUDY.replace("entries : Nat := 2", "entries : Nat := sorry"),
            "Base.lean": PROOF,
            "since.lean": DATA,
        }
        p.locator("input[type=file]").set_input_files(
            [
                {"name": name, "mimeType": "text/plain", "buffer": text.encode()}
                for name, text in files.items()
            ]
        )
        expect(p.get_by_label("Source file").locator("option")).to_have_count(3)
        self.press("Assess code")
        expect(p.locator("#detail")).to_contain_text("Unfinished program")
        result = json.loads(self.download("JSON report"))
        self.assertEqual(result, assess(files))
        self.assertEqual(result["summary"]["proofs_excluded"], 1)
        self.assertEqual(result["modules"]["local_edges"], 1)
        errors = [d["declaration"] for d in result["findings"] if d["severity"] == "error"]
        self.assertEqual(errors, ["entries"])
        self.press("Edit at line 8")
        editor = p.get_by_label("Lean source")
        expect(p.get_by_label("Source file")).to_have_value("Study.lean")
        self.assertEqual(
            editor.evaluate("e=>e.value.slice(e.selectionStart,e.selectionEnd)"), "sorry"
        )
        p.keyboard.insert_text("2")
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("1 resolved")
        after = json.loads(self.download("JSON report"))
        self.assertEqual(after["summary"]["proofs_excluded"], 1)
        self.assertEqual(after["score"]["severity"]["error"], 0)
        self.capture("header-repair")

    def fits(self):
        p = self.p
        self.assertLessEqual(
            p.evaluate("document.documentElement.scrollWidth"), p.evaluate("window.innerWidth")
        )
        self.assertLessEqual(
            p.locator(".module-paths").evaluate("e=>e.scrollWidth-e.clientWidth"), 1
        )

    def test_inferred_paths_are_identifiable_and_do_not_change_answers(self):
        for width in (320, 1280):
            self.p.set_viewport_size({"width": width, "height": 860})
            result = assess(EXAMPLE)
            self.open_report(result)
            self.press("Review paths")
            box = self.p.locator(".module-paths")
            expect(box).to_be_focused()
            expect(box).to_be_in_viewport()
            expect(box).to_contain_text("0 direct local imports")
            expect(box).to_contain_text("Possible directories")
            expect(box).to_contain_text("--source-root")
            self.assertEqual(json.loads(box.locator("code").inner_text()), list(ROOTS))
            self.fits()
            self.capture(f"paths-{width}")
            self.assertEqual(json.loads(self.download("JSON report")), result)
        self.assertFalse(self.requests)

    def test_resolved_paths_and_local_links(self):
        self.open_report(assess(EXAMPLE, Policy(source_roots=ROOTS)))
        expect(self.p.locator("#notices")).not_to_contain_text("Review paths")
        self.p.locator("[data-view=scope]").click()
        box = self.p.locator(".module-paths")
        expect(box).to_contain_text("3 direct local imports")
        expect(box).to_contain_text("Source directories")
        expect(box).not_to_contain_text("--source-root")
        self.p.locator("#coverage summary", has_text=USES).click()
        expect(self.p.locator("details[open]")).to_contain_text(MODEL)
        self.capture("paths-resolved")
        self.assertFalse(self.requests)

    def test_long_lists_fold_and_can_be_read_by_keyboard(self):
        roots = (*ROOTS, *(f"sources/library{i}" for i in range(13)))
        self.open_report(assess(EXAMPLE, Policy(source_roots=roots)))
        self.p.get_by_role("button", name="Review paths").press("Enter")
        details = self.p.locator(".module-paths details").first
        expect(details.locator("code")).to_be_hidden()
        details.locator("summary").press("Enter")
        expect(details.locator("code")).to_be_visible()
        self.assertEqual(json.loads(details.locator("code").inner_text()), sorted(roots))
        self.assertFalse(self.requests)

    def test_ambiguous_and_unmatched_paths_are_visible_as_text(self):
        self.p.set_viewport_size({"width": 320, "height": 800})
        path = "α team/" + "x" * 112 + "<b>example</b>"
        sources = {**EXAMPLE, "other/TransitTypes/Registry.lean": "theorem t : True := by sorry"}
        self.open_report(assess(sources, Policy(source_roots=(*ROOTS, "other", path))))
        self.press("Review paths")
        box = self.p.locator(".module-paths")
        expect(box).to_contain_text("1 ambiguous module name left unresolved")
        expect(box).to_contain_text("No selected paths under")
        expect(box).to_contain_text(path)
        expect(box.locator("b")).to_have_count(0)
        self.fits()
        self.assertFalse(self.requests)

    def test_tall_path_group_opens_at_its_heading(self):
        self.p.set_viewport_size({"width": 320, "height": 660})
        paths = {f"nested/{'α' * 130}/{i}/Sample{i}/Shape.lean": "def shape := 1" for i in range(6)}
        paths["Main.lean"] = "".join(f"import Sample{i}.Shape\n" for i in range(6))
        self.open_report(assess(paths))
        self.p.get_by_role("button", name="Review paths").press("Enter")
        box = self.p.locator(".module-paths")
        expect(box).to_be_focused()
        expect(box.locator("h3")).to_be_in_viewport(ratio=1)
        expect(box.locator("p", has_text="--source-root")).to_be_in_viewport(ratio=1)
        self.assertEqual(len(json.loads(box.locator("code").inner_text())), 6)
        self.fits()
        self.capture("paths-tall")
        self.assertFalse(self.requests)


class ClassroomTests(BrowserSession):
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

    def test_proof_only_revision_preserves_six_scores_and_real_hole(self):
        from tools.acceptance import WORKSHEET

        p = self.p
        p.set_viewport_size({"width": 375, "height": 812})
        p.goto(self.url)
        self.press("New assessment")
        editor = p.get_by_label("Lean source")
        text = WORKSHEET.replace("indexValue : Nat := 0", "indexValue : Nat := sorry")
        editor.fill(text)
        self.press("Assess code")
        expect(p.locator("#detail")).to_contain_text("Unfinished program")
        before = json.loads(self.download("JSON report"))
        self.assertEqual(before["summary"]["proofs_excluded"], 2)
        self.press("Revise code")
        changed = text.replace("by rfl", "by\n  exact sorry")
        editor.fill(changed)
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("0 new")
        after = json.loads(self.download("JSON report"))
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(after["summary"], before["summary"])
        self.assertEqual(after["comparison"]["new"], 0)
        self.assertEqual(after["comparison"]["resolved"], 0)
        self.assertEqual(self.download("Download Lean file"), changed)
        self.press(f"Edit at line {len(changed.splitlines())}")
        self.assertEqual(
            editor.evaluate("t=>t.value.slice(t.selectionStart,t.selectionEnd)"), "sorry"
        )
        p.keyboard.insert_text("0")
        self.press("Compare revision")
        expect(p.locator(".changes")).to_contain_text("1 resolved")
        repaired = json.loads(self.download("JSON report"))
        self.assertEqual(repaired["summary"]["proofs_excluded"], 2)
        self.assertFalse(any(d["rule"] == "COR001" for d in repaired["findings"]))
        self.capture("coursework")
