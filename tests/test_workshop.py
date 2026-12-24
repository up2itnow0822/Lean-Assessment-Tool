"""Execute the published workshop from the repository root, including its exit codes."""

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from tests.test_cli import cli


class NightWorkshop(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.out = Path(directory.name)

    def scan(self, case, directory, *options, expected=0):
        folder = self.out / directory
        result = cli(f"docs/workshop/{case}", "--bundle", str(folder), *options)
        self.assertEqual(result.returncode, expected, result.stderr)
        self.assertEqual(
            {file.suffix for file in folder.iterdir()}, {".json", ".html", ".md", ".sarif", ".txt"}
        )
        r = json.loads((folder / "report.json").read_bytes())
        self.assertEqual(r["gate"]["passed"], expected == 0)
        self.assertEqual(r["summary"]["proofs_excluded"], 1)
        self.assertEqual(r["summary"]["units"], 8)
        self.assertEqual(r["files"][0]["path"], "Night.lean")
        self.assertFalse(any("zeroFrames" in f["declaration"] for f in r["findings"]))
        return r

    def test_source_tour(self):
        a = self.scan("draft", "before")
        self.assertEqual(a["mode"], "source")
        self.assertEqual(a["score"]["overall"], 93)
        self.assertEqual(a["summary"]["checks"], 8)
        self.assertEqual({f["dimension"] for f in a["findings"]}, set(a["score"]["dimensions"]))
        self.assertEqual(
            {f["rule"] for f in a["findings"]},
            {
                "SEC001",
                "COR003",
                "CON007",
                "CON008",
                "CLR001",
                "CLR002",
                "FMT006",
                "FMT007",
                "COH002",
            },
        )
        self.assertEqual(a["files"][0]["cohesion"]["groups"], 5)
        b = self.scan(
            "reviewed",
            "after",
            "--baseline",
            str(self.out / "before/report.json"),
            "--fail-on",
            "warning",
        )
        self.assertEqual(b["comparison"]["resolved"], 13)
        self.assertEqual(b["comparison"]["score_delta"], 7)
        self.assertEqual(b["summary"]["checks"], 11)
        self.assertEqual(b["findings"], [])
        dependencies = {u["name"]: u["references"] for u in b["files"][0]["declarations"]}
        self.assertEqual(dependencies["Night.duration"], ["Night.settlingSeconds"])
        self.assertEqual(
            dependencies["Night.preview"],
            ["Night.Observation", "Night.duration", "Night.publicLabel", "Night.wholeMinutes"],
        )

    def test_spacing_opt_out_does_not_remove_the_other_observations(self):
        a = self.scan("draft", "before")
        filtered = self.scan("draft", "filtered", "--config", "docs/workshop/spacing.toml")
        self.assertEqual(filtered["policy"]["ignore"], ["FMT006", "FMT007"])
        self.assertEqual(
            filtered["findings"],
            [f for f in a["findings"] if f["rule"] not in {"FMT006", "FMT007"}],
        )

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_executable_contracts_include_contextual_privacy_and_exposure_time(self):
        flags = ("--trusted-lean", "--fail-on", "error")
        a = self.scan("draft", "failing", *flags, expected=1)
        self.assertEqual(a["mode"], "trusted")
        self.assertEqual(a["summary"]["checks"], 8)
        self.assertEqual(
            [(f["rule"], f["line"]) for f in a["findings"] if f["severity"] == "error"],
            [("COR011", i) for i in [37, 38, 39, 42, 43]],
        )
        b = self.scan("reviewed", "passing", *flags)
        self.assertEqual(b["summary"]["checks"], 11)
        self.assertFalse(b["summary"].get("unconfirmed_checks"))
        self.assertEqual(b["findings"], [])
