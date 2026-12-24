"""Real CLI contract, with no project code evaluation in the default path."""

import json
import os
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

from lean_assess import __version__
from lean_assess.inputs import MAX_FILE

ROOT = Path(__file__).resolve().parents[1]


def cli(*args, text=None, cwd=ROOT, env=None):
    return subprocess.run(
        [sys.executable, "-m", "lean_assess", *args],
        capture_output=True,
        input=text,
        text=True,
        cwd=cwd,
        timeout=45,
        check=False,
        env={**os.environ, **(env or {}), "PYTHONPATH": str(ROOT)},
    )


class CLITests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.wd = Path(tmp.name)
        self.code = self.wd / "Counts.lean"
        self.code.write_text("def count:Nat := sorry\n", encoding="utf-8")

    def test_version_matches_distribution_and_release_notes(self):
        manifest = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
        self.assertEqual(manifest["project"]["version"], __version__)
        version = cli("--version")
        self.assertEqual(version.returncode, 0, version.stderr)
        self.assertEqual(version.stdout.strip(), f"Lean Assessment Tool {__version__}")
        notes = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
        first_release = next(line for line in notes.splitlines() if line.startswith("## "))
        self.assertEqual(first_release.split()[1], __version__)
        product = (ROOT / ".agents/product-marketing.md").read_text(encoding="utf-8")
        labels = [line for line in product.splitlines() if line.startswith("Version ")]
        self.assertEqual(labels, [f"Version {__version__}"])

    def test_reports_and_exit_contract(self):
        out = self.wd / "result"
        result = cli(str(self.code), "--bundle", str(out), "--fail-on", "error")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(len(list(out.iterdir())), 5)
        report = json.loads((out / "report.json").read_text())
        self.assertFalse(report["gate"]["passed"])
        for ext in ("txt", "md", "html", "sarif"):
            self.assertIn("COR001", (out / f"report.{ext}").read_text())
        sarif = json.loads((out / "report.sarif").read_text())
        self.assertEqual(sarif["version"], "2.1.0")
        driver = sarif["runs"][0]["tool"]["driver"]
        self.assertEqual(driver["name"], "Lean Code Assesser")
        self.assertEqual(driver["fullName"], "Lean Assessment Tool")
        self.assertEqual(driver["version"], __version__)
        self.assertEqual(report["schema"], "lean-code-assesser/v1")
        for ext in ("txt", "md", "html"):
            self.assertIn("Lean Assessment Tool", (out / f"report.{ext}").read_text())
        self.assertEqual(len(sarif["runs"][0]["results"]), report["summary"]["findings"])
        first = sarif["runs"][0]["results"][0]
        self.assertEqual(first["locations"][0]["physicalLocation"]["region"]["startLine"], 1)
        self.assertEqual(first["level"], "error")
        self.assertEqual(cli(str(self.code), "--bundle", str(out)).returncode, 2)

    def test_recursive_and_no_external_access(self):
        sentinel = self.wd / "unexpected"
        self.code.write_text(f'#eval IO.FS.writeFile "{sentinel}" "ran"\n')
        (self.wd / ".lake").mkdir()
        (self.wd / ".lake" / "Fail.lean").write_text("def x := sorry")
        (self.wd / "link.lean").symlink_to(self.code)
        (self.wd / "sub").mkdir()
        (self.wd / "sub" / "Y.lean").write_text("def y : Nat := 1")
        (self.wd / "link").symlink_to(self.wd / "sub", target_is_directory=True)
        result = cli(".", "--format", "json", cwd=self.wd)
        self.assertFalse(sentinel.exists())
        self.assertEqual(result.returncode, 0, result.stderr)
        r = json.loads(result.stdout)
        self.assertEqual([f["path"] for f in r["files"]], ["Counts.lean", "sub/Y.lean"])
        self.assertIn("SEC005", result.stdout)
        self.assertNotIn(str(sentinel), result.stdout)
        self.assertEqual(cli("link/Y.lean", cwd=self.wd).returncode, 2)
        self.assertEqual(cli("link.lean", cwd=self.wd).returncode, 2)

    def test_explicit_config_and_baseline(self):
        config = self.wd / "policy.toml"
        config.write_text('ignore = ["CLR001"]\nline_length = 60\n[weights]\ncorrectness = 35\n')
        result = cli(str(self.wd), "--config", str(config), "-f", "json")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("CLR001", [d["rule"] for d in json.loads(result.stdout)["findings"]])
        old = self.wd / "before.json"
        old.write_text(result.stdout)
        args = [str(self.wd), "--config", str(config), "--baseline", str(old), "--fail-on", "error"]
        self.assertEqual(cli(*args).returncode, 0)
        self.assertEqual(cli(*args, "--min-dimension", "correctness=80").returncode, 1)
        self.code.write_text("def count : Nat := 1\ndef broken : String := sorry\n")
        self.assertEqual(cli(*args).returncode, 1)
        config.write_text("trusted_lean = true")
        self.assertEqual(cli(*args).returncode, 2)

    def test_invalid_and_oversized_sources(self):
        for data in [b"\xff", b"\x00", b"x" * (MAX_FILE + 1)]:
            self.code.write_bytes(data)
            result = cli(str(self.code))
            self.assertEqual(result.returncode, 2)
            self.assertNotIn("Traceback", result.stderr)
        self.assertEqual(cli(str(self.wd / "missing.lean")).returncode, 2)
        self.assertEqual(cli("-", "--min-score", "101", text="").returncode, 2)

    def test_stdin_doctor_and_documentation(self):
        result = cli("-", "--format", "json", text="def x : Nat := 2")
        self.assertEqual(json.loads(result.stdout)["files"][0]["path"], "Stdin.lean")
        self.assertIn("Self-test passed", cli("doctor").stdout)
        self.assertIn("COR001", cli("rules", "cor001").stdout)
        self.assertEqual(cli("rules", "ERROR").returncode, 2)
        self.assertIn("SEC004", cli("rules", "--json").stdout)

    def test_source_is_never_overwritten(self):
        original = self.code.read_bytes()
        self.assertEqual(cli(str(self.code), "-o", str(self.code)).returncode, 2)
        self.assertEqual(self.code.read_bytes(), original)

    def test_untrusted_strings_are_inert(self):
        name = "«</script><b>bad</b>»"
        code = f"def {name} : Nat := sorry\n"
        result = cli("-", "-f", "html", text=code)
        self.assertNotIn("</script><b>bad", result.stdout)
        self.assertIn("connect-src 'none'", result.stdout)
        self.assertNotIn("https://", result.stdout)
        result = cli("-", "-f", "markdown", text=code)
        self.assertNotIn("<b>bad", result.stdout)
