"""Black-box acceptance journeys for the installed lean-assess executable."""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def expect(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def run(wd: Path, *args: str, stdin: str | None = None, expected: int = 0) -> str:
    executable = shutil.which("lean-assess")
    if not executable:
        raise ValueError("Install the current wheel first")
    result = subprocess.run(
        [executable, *args],
        input=stdin,
        text=True,
        capture_output=True,
        cwd=wd,
        timeout=120,
        check=False,
    )
    expect(
        result.returncode == expected, f"Unexpected exit {result.returncode}. {result.stderr[:280]}"
    )
    return result.stdout


def reports(wd: Path) -> None:
    run(wd, str(ROOT / "examples"), "--bundle", "result")
    directory = wd / "result"
    content = {p.suffix: p.read_text(encoding="utf-8") for p in directory.iterdir()}
    expect(set(content) == {".html", ".md", ".json", ".txt", ".sarif"}, "Incomplete bundle")
    r = json.loads(content[".json"])
    expect(len(r["score"]["dimensions"]) == 6, "Missing dimension")
    expect(r["summary"]["proofs_excluded"] == 2, "Wrong number of example proofs")
    expect(all(d["advice"] and d["column"] > 0 for d in r["findings"]), "Incomplete evidence")
    expect(all("COR003" in body for body in content.values()), "Diverging report evidence")
    expect(json.loads(content[".sarif"])["version"] == "2.1.0", "Wrong SARIF version")
    print("Five reports agree on COR003. Every observation has repair guidance.")
    print(r["summary"])
    print(r["score"]["dimensions"])


def compare(wd: Path) -> None:
    code = "def bounded : Fin 3 := ⟨sorry, by sorry⟩"
    run(wd, "-", "-f", "json", "-o", "prior.json", stdin=code)
    args = ["-", "-f", "json", "--baseline", "prior.json", "--fail-on", "error"]
    changed = code.replace("by sorry", "by\n  sorry")
    same = json.loads(run(wd, *args, stdin=changed))
    expect(same["comparison"]["new"] == same["comparison"]["resolved"] == 0, "Proof edit leaked")
    expect(same["comparison"]["score_delta"] == 0, "Proof reflow changed the score")
    new = json.loads(run(wd, *args, stdin=changed + "\ndef other : Nat := sorry", expected=1))
    expect(not new["gate"]["passed"], "Regression did not fail the gate")
    fixed = json.loads(
        run(wd, *args, stdin="/-- A bounded value. -/\ndef bounded : Fin 3 := ⟨1, by decide⟩")
    )
    expect(fixed["comparison"]["resolved"] > 0, "Repair was not recognized")
    print("Proof reflow retained findings. A new program error failed the gate with exit 1.")
    print("After correcting the computation", fixed["comparison"])


def safety(wd: Path) -> None:
    code = '#eval IO.FS.writeFile "unexpected" "executed"\n'
    report = json.loads(run(wd, "-", "-f", "json", stdin=code))
    expect(not (wd / "unexpected").exists(), "Source was executed")
    expect("SEC005" in str(report["findings"]), "Elaboration boundary missing")
    (wd / "bad.toml").write_text("trusted_lean=true")
    run(wd, "-", "--config", "bad.toml", stdin=code, expected=2)
    run(wd, "-", "-o", "bad.toml", stdin=code, expected=2)
    expect((wd / "bad.toml").read_text() == "trusted_lean=true", "Existing output overwritten")
    print("Source remained inert. Invalid execution configuration and overwrite attempts exited 2.")


def trusted(wd: Path) -> None:
    code = """theorem excluded : True := by exact 0
def data : Nat := by exact 1
def bounded : Fin 3 := by
  refine ⟨1, ?_⟩
def broken : Nat := True.intro
"""
    r = json.loads(
        run(wd, "-", "--trusted-lean", "-f", "json", "--fail-on", "error", stdin=code, expected=1)
    )
    errors = [(d["rule"], d["line"]) for d in r["findings"] if d["severity"] == "error"]
    expect(errors == [("COR006", 5)], f"Unexpected errors {errors}")
    expect(r["summary"]["units"] == 3 and r["mode"] == "trusted", "Missing programs")
    print("Compiler kept a program type error, ignored a broken theorem and a proof-only subgoal.")
    print(r["files"][0]["compiler"], errors)


def graph(wd: Path) -> None:
    (wd / "A.lean").write_text("import B\ndef seed : Nat := 1\ndef f : Nat := seed+1")
    (wd / "B.lean").write_text("import A\ndef count : Nat := 2\ntheorem t : True := sorry")
    r = json.loads(run(wd, ".", "-f", "json"))
    expect(
        r["modules"]["local_edges"] == 2 and len(r["modules"]["cycle_groups"]) == 1, "Missing cycle"
    )
    expect(r["files"][0]["cohesion"]["links"] == 1, "Missing definition link")
    expect(sum(d["rule"] == "COH001" for d in r["findings"]) == 2, "Missing cycle evidence")
    print("Two import edges and one local definition reference detected.", r["modules"])


JOURNEYS = {
    "reports": reports,
    "compare": compare,
    "safety": safety,
    "trusted": trusted,
    "graph": graph,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("journey", choices=JOURNEYS)
    name = parser.parse_args().journey
    with tempfile.TemporaryDirectory() as path:
        cwd = Path(path).resolve()
        print(run(cwd, "--version").strip())
        JOURNEYS[name](cwd)
    print("PASS", name)


if __name__ == "__main__":
    main()
