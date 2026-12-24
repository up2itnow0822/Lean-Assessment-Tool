"""Input, output, rendering and trust boundaries, using the actual CLI and filesystem."""

import copy
import html
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.render import render

from .test_cli import cli


class SafetyTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / "Source.lean"
        self.src.write_text("def inc : Nat := sorry\n")
        self.real = self.root / "real"
        self.real.mkdir()

    def test_masked_numeric_and_boolean_excerpts(self):
        code = """def seats:Bool:=987654321
def internalCode : Bool := 0xDEADCAFE
def octCode : Bool := 0o127544
def largeCount : Bool := 1.2376e+47
def flag : Nat := Bool.false
def privateLabel : Nat := "contents to omit"
def emitted : Bool := -1e4
def invitation : String := true
def hexValue : UInt32 := 0xE1E2
def floatValue : Float := 1.0e-10
"""
        result = assess({"Values.lean": code})
        errors = [d["line"] for d in result["findings"] if d["rule"] == "COR010"]
        self.assertEqual(errors, list(range(1, 9)))
        for d in result["findings"]:
            if d["line"] <= 8:
                self.assertIn("…", d["excerpt"])
                for token in ("true", "false", "987654321", "DEADCAFE", "127544", "2376", "e4"):
                    self.assertNotIn(token, d["excerpt"])
        for kind in ("json", "html", "text", "markdown", "sarif"):
            body = render(result, kind)
            for marker in ("987654321", "DEADCAFE", "127544", "2376e", "contents to omit"):
                self.assertNotIn(marker, body)

    def test_read_and_output_paths_reject_symlink_ancestors(self):
        link = self.root / "link"
        link.symlink_to(self.real, target_is_directory=True)
        (self.real / "rules.toml").write_text("line_length=90")
        (self.real / "prev.json").write_text("{}")
        for flag, file in [
            ("-o", "review.txt"),
            ("--bundle", "sub/results"),
            ("--config", "rules.toml"),
            ("--baseline", "prev.json"),
        ]:
            with self.subTest(flag=flag):
                r = cli(str(self.src), flag, str(link / file))
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertIn("Symlink", r.stderr)
        self.assertEqual({p.name for p in self.real.iterdir()}, {"rules.toml", "prev.json"})

    def test_final_symlink_and_output_permissions(self):
        link = self.root / "config.toml"
        link.symlink_to(self.real / "rules.toml")
        (self.real / "rules.toml").write_text("line_length=90")
        self.assertEqual(cli(str(self.src), "--config", str(link)).returncode, 2)
        dest = self.real / "new" / "report"
        self.assertEqual(cli(str(self.src), "--bundle", str(dest)).returncode, 0)
        if os.name == "posix":
            for p in [dest, *dest.iterdir()]:
                self.assertEqual(p.stat().st_mode & 0o077, 0)

    def test_configuration_limit_and_unsupported_trust(self):
        path = self.root / "config.toml"
        for data in ["#" * 65537, "trusted_lake = true", "decisions = true", "ignore = ['bogus']"]:
            path.write_text(data)
            self.assertEqual(cli(str(self.src), "--config", str(path)).returncode, 2)

    def test_baseline_is_not_allowed_to_suppress_arbitrary_findings(self):
        source = {"Source.lean": "def inc : Nat := sorry"}
        valid = assess(source)
        for invalid in (None, "", False, {}, "a" * 31, "A" * 32, "x" * 32, [1]):
            bad = copy.deepcopy(valid)
            bad["findings"][0]["fingerprint"] = invalid
            with self.assertRaisesRegex(ValueError, "fingerprint"):
                assess(source, baseline=bad)
        valid["findings"].append(valid["findings"][0])
        with self.assertRaisesRegex(ValueError, "Repeated"):
            assess(source, baseline=valid)

    def test_limits_on_expanded_names(self):
        for source, pattern in [
            ("namespace A\n" * 257, "nesting"),
            ("namespace " + "N" * 1024, "Namespace"),
            ("open " + "A" * 2049, "identifier"),
            ("export " + "A" * 2049 + " (B)", "identifier"),
            ("def " + "n" * 2049 + " := 1", "identifier"),
        ]:
            with self.assertRaisesRegex(ValueError, pattern):
                assess({"Source.lean": source})

    @unittest.skipUnless(shutil.which("markdown-it"), "optional Markdown renderer")
    def test_rendered_markdown_does_not_turn_untrusted_text_into_links(self):
        payload = "![image](https://example.invalid/) [a](https://example.invalid/) <b>text</b>"
        old = assess({"old" + payload + ".lean": "def x : Nat := sorry"})
        data = assess({"new" + payload + ".lean": "def x : Nat := sorry"}, baseline=old)
        data["findings"][0]["message"] = payload
        self.assertTrue(data["comparison"]["possible_moves"])
        data["policy"]["exclude"] = [payload]
        data["policy"]["source_roots"] = [payload]
        data["modules"]["source_root_hints"] = [payload]
        data["modules"]["unmatched_source_roots"] = [payload]
        name = "Shipping & Returns/β | # " + chr(96) * 3 + payload + ".lean"
        finding = data["findings"][0]
        finding["path"] = name
        path = self.root / "review.md"
        path.write_text(render(data, "markdown"), encoding="utf-8")
        executable = shutil.which("markdown-it")
        if not executable:
            self.skipTest("Markdown renderer unavailable")
        result = subprocess.run(
            [executable, str(path)],
            timeout=5,
            check=True,
            text=True,
            capture_output=True,
        )
        location = f"{name}:{finding['line']}:{finding['column']}"
        self.assertIn(location, html.unescape(result.stdout))
        self.assertIn("Possible move from old" + payload + ".lean:1", html.unescape(result.stdout))
        self.assertIn("Exclusion patterns", html.unescape(result.stdout))
        self.assertIn("Missing files: old![image]", result.stdout)
        for label in ("Source directories", "Possible directories", "No selected paths under"):
            self.assertIn(label + " · ", result.stdout)
        self.assertIn("Added files: new![image]", result.stdout)
        self.assertIn("![image]", result.stdout)
        for element in ("<img ", "<a ", "<b>"):
            self.assertNotIn(element, result.stdout)

    def test_compiler_runner_is_bounded(self):
        from lean_assess.compiler import _run

        with self.assertRaisesRegex(ValueError, "output limit"):
            _run([sys.executable, "-c", "print('x'*2048)"], "", 3, limit=128)
        with self.assertRaisesRegex(ValueError, "timed out"):
            _run([sys.executable, "-c", "import time; time.sleep(5)"], "", 0.1)
        status, output = _run([sys.executable, "-c", "import sys; print(sys.stdin.read())"], "π", 2)
        self.assertEqual(status, 0)
        self.assertEqual(output.strip(), "π")
