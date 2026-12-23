"""A facade may expose predicates without itself containing a program."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.scoring import gate
from tests.test_import_visibility import BASE, DEFAULTS, PUBLIC_ALL, errors

FORWARDED = "module\npublic import Account\n"
CLIENT = """module
import Gateway
namespace Bank
def accepted : Live := sorry
end Bank
def count : Nat := 5
"""
SOURCES = {"Account.lean": BASE, "Gateway.lean": FORWARDED, "Client.lean": CLIENT}


def project(route, client):
    return assess({**SOURCES, "Gateway.lean": route, "Client.lean": client})


class ReExports(unittest.TestCase):
    def test_only_selected_reexports_change_scope(self):
        initial = assess(SOURCES)
        self.assertFalse(errors(initial))
        self.assertEqual(initial["summary"]["proofs_excluded"], 1)
        self.assertEqual(initial["modules"]["local_edges"], 0)
        self.assertTrue(gate(initial, fail_on="error")["passed"])
        self.assertEqual(
            errors(assess({"Client.lean": CLIENT, "Account.lean": BASE})),
            [("COR001", "Bank.accepted")],
        )
        moved = {"sources/" + k: v for k, v in SOURCES.items()}
        self.assertFalse(errors(assess(moved, Policy(source_roots=("sources",)))))

    def test_private_import_at_a_hop_blocks_public_reexport(self):
        # A different module supplies real program data named Live.
        p = {
            **SOURCES,
            "Data.lean": "module public abbrev Live := Nat",
            "Gateway.lean": "module import Account",
            "Client.lean": CLIENT.replace("import Gateway", "import Gateway import Data"),
        }
        self.assertEqual(errors(assess(p)), [("COR001", "Bank.accepted")])
        r = project("module import Account", CLIENT.replace("import Gateway", "import all Gateway"))
        self.assertFalse(errors(r))

    def test_data_reexport_can_shadow_a_proposition(self):
        p = {
            "Law.lean": "module public def Live : Prop := True",
            "Types.lean": "module namespace Bank\npublic abbrev Live := Nat\nend Bank",
            "Gateway.lean": "module public import Types",
            "Client.lean": CLIENT.replace("import Gateway", "import Law import Gateway"),
        }
        clean = assess(p | {"Client.lean": p["Client.lean"].replace("sorry", "0")})
        current = assess(p, baseline=clean)
        self.assertEqual(errors(current), [("COR001", "Bank.accepted")])
        self.assertFalse(gate(current, fail_on="error")["passed"])

    def test_import_all_visibility_stops_at_an_ordinary_edge(self):
        use = CLIENT.replace("import Gateway", "import all Gateway")
        self.assertFalse(errors(project("module import Account", use)))
        self.assertFalse(errors(project("module public import Account", use)))
        self.assertEqual(
            errors(project("module import all Account", use)), [("COR001", "Bank.accepted")]
        )

    def test_public_and_private_routes_do_not_depend_on_order(self):
        gateway = "module public import Account import all Account"
        client = """module public import Gateway import all Gateway
namespace Bank
public def checked : Live := sorry
def count : Live := sorry
end Bank
"""
        for route in (gateway, "module import all Account public import Account"):
            r = project(route, client)
            self.assertEqual(errors(r), [("COR001", "Bank.count")])
            self.assertEqual(r["summary"]["proofs_excluded"], 1)

    def test_default_and_implementation_visibility_through_several_routes(self):
        report = assess(
            {
                "Account.lean": BASE,
                "Channel.lean": PUBLIC_ALL,
                "Gateway.lean": PUBLIC_ALL.replace("Account", "Channel"),
                "Client.lean": PUBLIC_ALL.replace("Account", "Gateway") + DEFAULTS,
            }
        )
        self.assertEqual(
            errors(report),
            [("COR001", "Bank.rate"), ("COR001", "Bank.balance"), ("COR001", "Bank.balance")],
        )

    def test_legacy_chain_with_diamond_reports_direct_edges_once(self):
        code = {
            "Domain.lean": "def IsGood : Prop := True",
            "Left.lean": "import Domain\ndef applyL := 1",
            "Right.lean": "import Domain\ndef applyR := 1",
            "Gateway.lean": "import Left import Right\ndef entry := applyL+applyR",
            "Client.lean": "import Gateway\ndef ok : IsGood := sorry\ndef f := entry",
        }
        r = assess(code)
        self.assertFalse(errors(r))
        self.assertEqual(r["modules"]["local_edges"], 5)
        self.assertEqual(r, assess(dict(reversed(code.items()))))

    def test_cycle_does_not_reexport_back_into_itself(self):
        code = {
            "A.lean": "import B\ndef ok : P := sorry\ndef entry := 5",
            "B.lean": "import A\ndef P : Prop := True",
            "C.lean": "import A\ndef missing : P := sorry",
        }
        r = assess(code)
        self.assertEqual(r["modules"]["cycle_groups"], [["A.lean", "B.lean"]])
        self.assertEqual(errors(r), [("COR001", "missing")])
        self.assertEqual(r["summary"]["proofs_excluded"], 1)
        self.assertEqual(r, assess(dict(reversed(code.items()))))

    def test_deep_forwarding_modules_do_not_recurse_or_add_edges(self):
        code = {f"F{i}.lean": f"import F{i + 1}" for i in range(1450)}
        code["F1450.lean"] = "def Allowed : Prop := True"
        code["Client.lean"] = "import F0\ndef ok : Allowed := sorry\ndef rate : Nat := sorry"
        r = assess(code)
        self.assertEqual(r["modules"]["local_edges"], 0)
        self.assertEqual(errors(r), [("COR001", "rate")])
        self.assertEqual(r["summary"]["proofs_excluded"], 1)


@unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
class CompiledRoutes(unittest.TestCase):
    def test_reexports_match_a_compiled_three_module_project(self):
        client = CLIENT.replace("import Gateway", "import all Gateway")
        cases = [
            (FORWARDED, CLIENT, []),
            ("module import Account", client, []),
            ("module import all Account", client, [("COR001", "Bank.accepted")]),
            (
                PUBLIC_ALL,
                PUBLIC_ALL.replace("Account", "Gateway") + DEFAULTS,
                [("COR001", "Bank.rate"), ("COR001", "Bank.balance"), ("COR001", "Bank.balance")],
            ),
        ]
        with tempfile.TemporaryDirectory() as wd:
            folder = Path(wd)
            env = {
                **os.environ,
                "LEAN_PATH": wd,
                "PYTHONPATH": str(Path(__file__).resolve().parents[1]),
            }

            def build(name):
                subprocess.run(
                    ["lean", "-o", name + ".olean", name + ".lean"],
                    cwd=wd,
                    check=True,
                    capture_output=True,
                    timeout=90,
                    env=env,
                )

            (folder / "Account.lean").write_text(BASE, encoding="utf-8")
            build("Account")
            for route, text, expected in cases:
                with self.subTest(route=route):
                    (folder / "Gateway.lean").write_text(route, encoding="utf-8")
                    (folder / "Client.lean").write_text(text, encoding="utf-8")
                    build("Gateway")
                    cmd = [
                        sys.executable,
                        "-m",
                        "lean_assess",
                        "--trusted-lean",
                        "Client.lean",
                        "-f",
                        "json",
                    ]
                    out = subprocess.run(
                        cmd, cwd=wd, env=env, check=True, capture_output=True, text=True, timeout=90
                    )
                    self.assertEqual(errors(json.loads(out.stdout)), expected)
                    self.assertEqual(errors(project(route, text)), expected)
