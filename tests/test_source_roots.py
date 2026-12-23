"""Unbuilt library layouts. Source roots map selected labels, never discover files."""

import json
import tempfile
import unittest
from pathlib import Path
from typing import Any
from urllib.parse import unquote

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.render import render

from .test_cli import cli

ROOTS = ("apps/mobile/logic", "packages/domain")
MODEL = "packages/domain/TransitTypes/Registry.lean"
USES = "apps/mobile/logic/Transit/Station.lean"
SHOW = "apps/mobile/logic/Transit/Monitor.lean"
EXAMPLE = {
    MODEL: """namespace TransitTypes
def Registered (line : Nat) : Prop := line > 0
def lineNo (idx : Nat) : Nat := idx + 1
end TransitTypes
""",
    USES: """import TransitTypes.Registry
def firstLine : Nat := TransitTypes.lineNo 0
def registered : TransitTypes.Registered 1 := sorry
def sign : String := sorry
""",
    SHOW: """import Transit.Station
import TransitTypes.Registry
def status : String := sign ++ toString (TransitTypes.lineNo 0)
theorem positive : firstLine > 0 := by decide
""",
}


def policy_from_settings(value: Any):
    """Dynamically loaded settings may have the wrong shape."""
    return Policy(source_roots=value)


def holes(r):
    return [(d["path"], d["line"]) for d in r["findings"] if d["rule"] == "COR001"]


class SourceRoots(unittest.TestCase):
    def test_hints_never_hide_a_possible_program_issue(self):
        r = assess(EXAMPLE)
        self.assertEqual(holes(r), [(USES, 3), (USES, 4)])
        self.assertEqual(r["modules"]["local_edges"], 0)
        self.assertEqual(r["modules"]["source_root_hints"], list(ROOTS))
        self.assertNotIn("source_roots", r["policy"])
        self.assertIn("--source-root", render(r, "text"))
        self.assertIn("packages/domain", render(r, "markdown"))

    def test_explicit_layout_maps_predicates_and_module_graph(self):
        p = Policy(source_roots=ROOTS)
        r = assess(EXAMPLE, p)
        self.assertEqual(r["modules"]["local_edges"], 3)
        self.assertEqual(r["modules"].get("source_root_hints", []), [])
        self.assertEqual(r["summary"]["proofs_excluded"], 2)
        self.assertEqual(holes(r), [(USES, 4)])
        self.assertEqual(r["policy"]["source_roots"], list(ROOTS))
        self.assertEqual({f["path"] for f in r["files"]}, set(EXAMPLE))
        station = next(f for f in r["files"] if f["path"] == USES)
        self.assertEqual(station["local_imports"], [MODEL])
        changed = {
            **EXAMPLE,
            USES: EXAMPLE[USES].replace("1 := sorry", "1 := by exact Nat.zero_lt_one"),
        }
        updated = assess(changed, p, baseline=r)
        self.assertEqual(updated["score"], r["score"])
        self.assertEqual(updated["comparison"]["new"], 0)
        self.assertEqual(updated["comparison"]["resolved"], 0)
        self.assertEqual(
            assess(dict(reversed(EXAMPLE.items())), Policy(source_roots=tuple(reversed(ROOTS)))), r
        )

    def test_duplicate_modules_including_a_proof_only_file(self):
        files = {**EXAMPLE, "alt/TransitTypes/Registry.lean": "theorem marker : True := by trivial"}
        r = assess(files, Policy(source_roots=(*ROOTS, "alt")))
        self.assertEqual(holes(r), [(USES, 3), (USES, 4)])
        self.assertEqual(r["modules"]["ambiguous_imports"], 1)
        self.assertEqual(r["modules"]["local_edges"], 1)
        self.assertNotIn("alt", r["modules"].get("source_root_hints", []))
        r = assess(files, Policy(source_roots=ROOTS))
        self.assertEqual(holes(r), [(USES, 4)])
        self.assertEqual(r["modules"]["local_edges"], 3)

    def test_hint_for_checkout_root_and_ambiguity_in_import_only_modules(self):
        settings = Policy(source_roots=("app",))
        f = {"app/All.lean": "import Forms.Valid", "Forms/Valid.lean": "def count := 1"}
        r = assess(f, settings)
        self.assertEqual(r["modules"]["source_root_hints"], ["."])
        self.assertEqual(r["modules"]["local_edges"], 0)
        resolved = assess(f, Policy(source_roots=(".", "app")))
        self.assertEqual(resolved["modules"], {"local_edges": 0, "cycle_groups": []})
        f["nested/Forms/Valid.lean"] = "def doc := 2"
        for src in ("import Forms.Valid", "import Forms.Valid\ndef use := count"):
            r = assess({**f, "app/All.lean": src}, settings)
            self.assertEqual(r["modules"]["ambiguous_imports"], 1)
            self.assertNotIn("source_root_hints", r["modules"])
            self.assertEqual(r["modules"]["local_edges"], 0)

    def test_cross_file_cycle_counts_toward_the_file_limit(self):
        # 20,000 actual program holes. The last observation arrives through the module graph.
        row = ", ".join(["sorry"] * 10)
        holes = ",\n  ".join([row] * 2000)
        code = f"import B\n/-- Batch review. -/\ndef missing : List Nat := [\n  {holes}]"
        files = {"libs/A.lean": code, "libs/B.lean": "def count := 1"}
        policy = Policy(source_roots=("libs",), declaration_lines=3000)
        report = assess(files, policy)
        self.assertEqual(report["files"][0]["finding_count"], 20_000)
        files["libs/B.lean"] = "import A\ndef count := 1"
        with self.assertRaisesRegex(ValueError, "Too many findings in libs/A.lean"):
            assess(files, policy)

    def test_cycles_cross_roots_without_renaming_quoted_dots(self):
        a = "α team/sources/Routes/Day.One.lean"
        b = "core/lib/Depot/Schedule.lean"
        sources = {
            a: "import Depot.Schedule\ndef fromDepot : Nat := 1",
            b: "import Routes.«Day.One»\ndef next : Nat := 2",
        }
        p = Policy(source_roots=("α team/sources", "core/lib"))
        r = assess(sources, p)
        self.assertEqual(r["modules"]["cycle_groups"], [sorted([a, b])])
        cycles = sorted(
            (d["path"], d["line"], d["column"]) for d in r["findings"] if d["rule"] == "COH001"
        )
        self.assertEqual(cycles, sorted([(a, 1, 8), (b, 1, 8)]))
        sarif = json.loads(render(r, "sarif"))["runs"][0]
        self.assertEqual(sarif["properties"]["sourceRoots"], sorted(p.source_roots))
        self.assertEqual(sarif["properties"]["modules"], r["modules"])
        paths = {
            unquote(s["locations"][0]["physicalLocation"]["artifactLocation"]["uri"])
            for s in sarif["results"]
        }
        self.assertEqual(paths, set(sources))

    def test_file_and_region_counts_in_the_summary(self):
        text = "def price : Nat := 1\ntheorem priced : price = 1 := by rfl"
        r = assess({"Price.lean": text})
        for kind in ("markdown", "text"):
            self.assertIn(
                "1 file · 1 program unit · 1 program line · 1 proof and 0 embedded regions excluded",
                render(r, kind),
            )
        self.assertIn("1 finding", render(r, "text"))
        self.assertNotIn("1 findings", render(r, "text"))

    def test_layout_policy_baseline_and_restricted_paths(self):
        old = assess(EXAMPLE)
        p = Policy(source_roots=("packages//domain/", "./apps/mobile/logic", ROOTS[0]))
        self.assertEqual(tuple(p.source_roots), ROOTS)
        with self.assertRaisesRegex(ValueError, "policy"):
            assess(EXAMPLE, p, old)
        subset = assess({USES: EXAMPLE[USES]}, p)
        self.assertEqual(subset["modules"]["unmatched_source_roots"], ["packages/domain"])
        self.assertIn("packages/domain", render(subset, "text"))
        for root in (
            "",
            "..",
            "./x/../y",
            "/absolute",
            "D:/absolute",
            "D:local",
            "./C:/test",
            "bad\\name",
            "one\ntwo",
            "bad\u202eend",
            None,
            5,
        ):
            with self.subTest(root=root), self.assertRaises(ValueError):
                policy_from_settings((root,))
        for x in ("string", None, {}, [[]]):
            with self.subTest(x=x), self.assertRaises(ValueError):
                policy_from_settings(x)

    def test_explicit_root_choice_resolves_an_ambiguous_default(self):
        sources = {
            "Use.lean": "import Menu.Rates\ndef localValue : Listed 1 := sorry\ndef spare : Nat := 1",
            "lib/Menu/Rates.lean": "def Listed (n : Nat) : Prop := n = 1",
            "src/Menu/Rates.lean": "def Listed (n : Nat) : Type := Fin n",
        }
        r = assess(sources)
        self.assertEqual(r["modules"]["ambiguous_imports"], 1)
        self.assertEqual(r["modules"]["local_edges"], 0)
        self.assertEqual(len(holes(r)), 1)
        for root, expected in (("lib", 0), ("src", 1)):
            r = assess(sources, Policy(source_roots=(".", root)))
            self.assertEqual(r["modules"]["local_edges"], 1)
            self.assertEqual(len(holes(r)), expected)

    def test_cli_matches_explicit_toml_and_does_not_expand_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            checkout = Path(tmp) / "Campus Transit"
            for name, text in EXAMPLE.items():
                path = checkout / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            (checkout / "policy.toml").write_text(
                'source_roots = ["packages/domain","apps/mobile/logic"]\n'
            )
            (checkout / "lakefile.lean").write_text('#eval IO.println "never run me"\n')
            args = ["apps", "packages", "-f", "json", "--project-root", "."]
            flags = ["--source-root", ROOTS[1], "--source-root", ROOTS[0]]
            explicit = cli(*args, *flags, cwd=checkout)
            policy = cli(*args, "--config", "policy.toml", cwd=checkout)
            self.assertEqual(explicit.returncode, 0, explicit.stderr)
            self.assertEqual(explicit.stdout, policy.stdout)
            r = json.loads(explicit.stdout)
            self.assertEqual(holes(r), [(USES, 4)])
            self.assertEqual(len(r["files"]), 3)
            self.assertNotIn(str(checkout), explicit.stdout)
            prior = checkout / "earlier.json"
            prior.write_text(explicit.stdout, encoding="utf-8")
            targeted = cli(
                USES,
                MODEL,
                "--project-root",
                ".",
                *flags,
                "--baseline",
                str(prior),
                "--fail-on",
                "error",
                "-f",
                "json",
                cwd=checkout,
            )
            self.assertEqual(targeted.returncode, 0, targeted.stderr)
            current = json.loads(targeted.stdout)
            self.assertEqual(current["comparison"]["missing_files"], [SHOW])
            self.assertEqual(current["comparison"]["new"], 0)
            self.assertEqual(current["modules"]["local_edges"], 1)
            for bad in (
                ["--source-root", "../outside"],
                ["-", "--source-root", "campus"],
                ["--source-root", ""],
            ):
                with self.subTest(bad=bad):
                    c = cli(*bad, cwd=checkout, text="")
                    self.assertEqual(c.returncode, 2)
                    self.assertEqual(c.stdout, "")
