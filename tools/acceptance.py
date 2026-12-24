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


def scope(wd: Path) -> None:
    for version in ("previous", "revised"):
        root = wd / version
        root.mkdir()
        (root / "Queue.lean").write_text('def fallback : String := "none"')
        body = "items.head!" if version == "previous" else "items.headD fallback"
        (root / "Review.lean").write_text(
            "import Queue\n/-- Next item. -/\ndef next (items : List String) : String := " + body
        )
    run(wd, "previous", "-f", "json", "-o", "old.json")
    args = ["--baseline", "old.json", "-f", "json"]
    complete = json.loads(run(wd, "revised", *args))["comparison"]
    subset = json.loads(run(wd, "revised/Review.lean", *args))["comparison"]
    expect(complete["retained"] == complete["resolved"] == 1, "Expected exactly one repair")
    expect(complete["score_delta"] == 3, "Expected the change in access safety to raise the score")
    expect(subset["out_of_scope"] == subset["resolved"] == 1, "Missing files counted as repairs")
    expect(subset["missing_files"] == ["Queue.lean"], "Missing path not reported")
    expect(subset["score_delta"] is None, "Incomparable scores")
    print("Two files", complete)
    print("One file omitted", subset)


def arguments(wd: Path) -> None:
    code = """example (Test : Nat → Prop) : Test 1 := by sorry
structure Box where
  count : Nat := by exact sorry
  valid : count = count := sorry
def a : Fin 3 := @Fin.mk 3 sorry (by sorry)
def b : Fin 3 := Fin.mk (n := 3) 1 sorry
def c : Option (Fin 3) := some ⟨by exact sorry, by sorry⟩
def d (xs : List Nat) : Nat := xs.head sorry
"""
    for mode in ([], ["--trusted-lean"]):
        r = json.loads(
            run(wd, "-", *mode, "-f", "json", "--fail-on", "error", stdin=code, expected=1)
        )
        holes = [d["line"] for d in r["findings"] if d["rule"] == "COR001"]
        expect(holes == [3, 5, 7], "Wrong data or proof positions")
        expect(r["summary"]["proofs_excluded"] == 1, "Missed predicate argument")
        print(r["mode"], "unfinished values on lines", holes, "with one proof excluded")


def conditional(wd: Path) -> None:
    code = """structure Buffer where
  data : Array Nat
instance : GetElem Buffer Nat Nat fun b i => i < b.data.size where
  getElem _ _ _ := sorry
def selected (i n : Nat) : if i < n then Nat else UInt8 := sorry
def proof (i n : Nat) : if i < n then (i < n) else (n ≤ i) := by sorry
"""
    for mode in ([], ["--trusted-lean"]):
        r = json.loads(
            run(wd, "-", *mode, "-f", "json", "--fail-on", "error", stdin=code, expected=1)
        )
        errors = [(d["rule"], d["line"]) for d in r["findings"] if d["severity"] == "error"]
        expect(errors == [("COR001", 4), ("COR001", 5)], f"Wrong data positions {errors}")
        expect(r["summary"]["proofs_excluded"] == 1, "Missed a propositional conditional")
        print(r["mode"], "found unfinished implementations in the instance and conditional", errors)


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


def literals(wd: Path) -> None:
    code = """def available : Nat := false
def departure : String := true
def active : Bool := "private string"
def separator : Char := "-"
def label : Option String := "pending"
def statusCode : Bool := 1
theorem excluded : True := by exact 7
"""
    for flags, rule in (([], "COR010"), (["--trusted-lean"], "COR006")):
        raw = run(wd, "-", "-f", "json", "--fail-on", "warning", *flags, stdin=code, expected=1)
        r = json.loads(raw)
        items = [(i["rule"], i["line"]) for i in r["findings"] if i["dimension"] == "correctness"]
        expect(items == [(rule, i) for i in (1, 2, 3, 4, 6)], f"Unexpected diagnostic set {items}")
        expect(r["summary"]["proofs_excluded"] == 1, "Excluded theorem entered the assessment")
        if not flags:
            expect("private string" not in raw, "Literal content leaked")
        print(r["mode"], items)
    print("Five mismatches. The Option conversion and broken theorem stayed out of the results.")


def repository(wd: Path) -> None:
    module = wd / "Parcel"
    module.mkdir()
    path = module / "Queue.lean"
    path.write_text("def nextRef (xs : List Nat) : Nat := xs.head!\n")
    (wd / "Other.lean").write_text("def missing : Nat := sorry\n")
    run(wd, ".", "-f", "json", "-o", "before.json")
    args = ["--project-root", ".", "--baseline", "before.json", "--fail-on", "warning"]
    run(wd, "Parcel/Queue.lean", *args, "--bundle", "selected")
    result = json.loads((wd / "selected/report.json").read_text())
    c = result["comparison"]
    expect(
        [c["new"], c["retained"], c["resolved"], c["out_of_scope"]] == [0, 2, 0, 2],
        "Unexpected change counts",
    )
    expect(c["score_delta"] is None and c["missing_files"] == ["Other.lean"], "Scope mismatch")
    sarif = json.loads((wd / "selected/report.sarif").read_text())
    rows = sarif["runs"][0]["results"]
    expect(len(rows) == 2, "Missing SARIF results")
    for row in rows:
        uri = row["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        expect(wd / uri == path and row["baselineState"] == "unchanged", "Mislocated SARIF result")
    path.write_text("def nextRef (xs : List Nat) : Nat := sorry\n")
    run(wd, "Parcel", *args, expected=1)
    run(wd, "Other.lean", "--project-root", "Parcel", expected=2)
    print(
        "Retained two anchored results, excluded two out of scope. Real change exited 1, outside input exited 2."
    )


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


def layout(wd: Path) -> None:
    domain = "packages/domain"
    client = "apps/mobile/logic"
    registry = wd / domain / "Routes/Registry.lean"
    station = wd / client / "Transit/Station.lean"
    monitor = wd / client / "Transit/Monitor.lean"
    registry.parent.mkdir(parents=True)
    station.parent.mkdir(parents=True)
    registry.write_text("def Active (n : Nat) : Prop := n > 0\n")
    code = "import Routes.Registry\ndef evidence : Active 1 := {}\ndef sign : Nat := {}\n"
    station.write_text(code.format("by exact Nat.zero_lt_one", "1"))
    monitor.write_text("import Routes.Registry\nimport Transit.Station\ndef status := sign\n")
    args = [".", "--project-root", ".", "-f", "json", "--fail-on", "error"]
    plain = json.loads(run(wd, *args))
    expect(plain["modules"]["source_root_hints"] == [client, domain], "Missing directory hint")
    flags = ["--source-root", domain, "--source-root", client]
    run(wd, *args, *flags, "-o", "before.json")
    station.write_text(code.format("sorry", "1"))
    (wd / "project.toml").write_text('source_roots = ["' + client + '", "' + domain + '"]\n')
    same = json.loads(run(wd, *args, "--config", "project.toml", "--baseline", "before.json"))
    expect(same["modules"]["local_edges"] == 3, "Local import was lost")
    expect(same["summary"]["proofs_excluded"] == 1, "Lost evidence of imported predicate")
    expect(
        same["comparison"]["new"] == same["comparison"]["score_delta"] == 0,
        "Proof edit changed assessment",
    )
    station.write_text(code.format("sorry", "sorry"))
    run(wd, *args, *flags, "--baseline", "before.json", "--bundle", "revision", expected=1)
    r = json.loads((wd / "revision/report.json").read_text())
    errors = [(d["path"], d["rule"], d["line"]) for d in r["findings"] if d["severity"] == "error"]
    expect(errors == [(station.relative_to(wd).as_posix(), "COR001", 3)], str(errors))
    run(wd, *args, "--baseline", "before.json", expected=2)
    print(
        "Three local edges. CLI and TOML agreed. The proof passed, the program hole failed, and a changed layout was rejected."
    )


def markup(wd: Path) -> None:
    code = """import Lean.Data.Html
open Lean
syntax "fragment%" "{" "(" num "}" : term
macro_rules
  | `(fragment%{($n:num}) => `($n)
def number : Nat := fragment%{(4}
theorem hidden : number = 4 := by exact False
def stamp : Html := html%{<p>PRIVATE_MARKER sorry (<!-- } -->{(by exact sorry : Html)}</p>}
#html html%{<p>{(["lane"].head!)}</p>}
"""
    for flags in ([], ["--trusted-lean"]):
        raw = run(wd, "-", "-f", "json", "--fail-on", "error", *flags, stdin=code, expected=1)
        r = json.loads(raw)
        items = [(d["rule"], d["line"], d["column"]) for d in r["findings"]]
        expected = code.splitlines()[7].rindex("sorry") + 1
        expect([x for x in items if x[0] == "COR001"] == [("COR001", 8, expected)], str(items))
        expect("PRIVATE_MARKER" not in raw, "HTML text leaked")
        expect(r["summary"]["units"] == 5, "Lost a program unit")
        expect(
            ("SEC005", 9, 1) in items and ("COR003", 9, 27) in items, "Missing evaluated command"
        )
        expect(r["summary"]["proofs_excluded"] == 1, "Lost an excluded proof")
        expect(not any(x[0] in {"COR005", "COR006"} for x in items), "Misattributed error")
        print(r["mode"], items)
    print("Both engines retained one program hole and the declarations after the quotation.")


def decisions(wd: Path) -> None:
    path = wd / "Routes.lean"
    data = "".join(
        f"/-- Route {i}. -/\ndef route{i} (xs : List Nat) : Nat := xs.headD {i}\n"
        for i in range(36)
    )
    path.write_text(data, encoding="utf-8")
    run(wd, path.name, "-f", "json", "-o", "previous.json")
    path.write_text(data.replace("xs.headD 35", "xs.head!"), encoding="utf-8")
    run(
        wd,
        path.name,
        "--baseline",
        "previous.json",
        "--fail-on",
        "warning",
        "--bundle",
        "review",
        expected=1,
    )
    review = wd / "review"
    report = json.loads((review / "report.json").read_text(encoding="utf-8"))
    expect(report["score"]["overall"] == 100, "Expected a rounded 100")
    expect(report["comparison"]["score_delta"] == 0, "Unexpected score change")
    expect(not report["gate"]["passed"], "A new warning must fail the gate")
    for kind in ("txt", "md", "html"):
        body = (review / f"report.{kind}").read_text(encoding="utf-8")
        expect("1 new finding at warning or higher" in body, f"Missing reason in {kind}")
    print("Score 100, one new warning, gate exit 1. Text, Markdown and HTML include the reason.")


WORKSHEET = """/-- Recognize the first position. -/
def atStart (n : Nat) : Bool := n == 0
/-- Two positions coincide. -/
def Coincide (n m : Nat) : Prop := n = m
section
local infix:50 " | " => Coincide
example : let position := 0; atStart position := by rfl
example : 3 | 3 := by rfl
end
/-- First position. -/
def indexValue : Nat := 0
"""


def coursework(wd: Path) -> None:
    changed = WORKSHEET.replace("by rfl", "by\n  exact sorry")
    broken = changed.replace("indexValue : Nat := 0", "indexValue : Nat := sorry")
    for name, mode in [("source", []), ("trusted", ["--trusted-lean"])]:
        args = ["-", *mode, "-f", "json", "--fail-on", "error"]
        baseline = f"{name}.json"
        run(wd, *args, "-o", baseline, stdin=WORKSHEET)
        before = json.loads((wd / baseline).read_text(encoding="utf-8"))
        args.extend(["--baseline", baseline])
        after = json.loads(run(wd, *args, stdin=changed))
        expect(before["summary"]["proofs_excluded"] == 2, "Proof counted as a program")
        expect(before["summary"] == after["summary"], "Proof edit changed program scope")
        expect(before["score"] == after["score"], "Proof edit affected a dimension")
        expect(after["comparison"]["new"] == after["comparison"]["resolved"] == 0, "Unstable IDs")
        data = json.loads(run(wd, *args, stdin=broken, expected=1))
        issues = [(f["rule"], f["declaration"]) for f in data["findings"] if f["state"] == "new"]
        expect(issues == [("COR001", "indexValue")], f"Unexpected new findings {issues}")
        print(name, after["comparison"], issues)
    print("Two proof edits preserved the gate. A program hole failed it in both modes.")


RECORDS = """def active : Bool := true
structure Batch where
  wrap ::
    active : Type
    payload : active := sorry
    valid : True
def row : Batch := { active := Nat, payload := sorry, valid := by trivial }
"""


def records(wd: Path) -> None:
    """A record field overrides an outer Boolean. Changing its proof is gate-neutral."""
    edited = RECORDS.replace("by trivial", "by have auditProof926 : True := trivial; exact sorry")
    for name, mode in [("source", []), ("trusted", ["--trusted-lean"])]:
        previous = name + ".json"
        args = ["-", *mode, "--fail-on", "error"]
        run(wd, *args, "-f", "json", "-o", previous, stdin=RECORDS, expected=1)
        before = json.loads((wd / previous).read_text(encoding="utf-8"))
        lines = [d["line"] for d in before["findings"] if d["rule"] == "COR001"]
        expect(lines == [5, 7], "Missing the data default or the payload")
        run(wd, *args, "--baseline", previous, "--bundle", name, stdin=edited)
        after = json.loads((wd / name / "report.json").read_text(encoding="utf-8"))
        expect(before["score"] == after["score"], "Proof change affected the score")
        delta = after["comparison"]
        expect(delta["new"] == delta["resolved"] == 0, "Proof change affected findings")
        reports = list((wd / name).glob("report.*"))
        expect(len(reports) == 5, "Incomplete report set")
        for path in reports:
            expect("auditProof926" not in path.read_text(encoding="utf-8"), "Proof in excerpt")
        print(name, "retained two data errors and excluded the proof across all five reports")


def headers(wd: Path) -> None:
    text = """import«Std»def broken : Nat := sorry
theorem hidden : True := by
  have proofLabel983 : True := trivial
  exact proofLabel983
def visit : Nat := 7"""
    for name, flags in (("source", []), ("trusted", ["--trusted-lean"])):
        run(wd, "-", *flags, "--fail-on", "error", "--bundle", name, stdin=text, expected=1)
        files = list((wd / name).glob("report.*"))
        expect(len(files) == 5, "Missing report")
        for file in files:
            output = file.read_text(encoding="utf-8")
            expect("COR001" in output and "proofLabel983" not in output, "Wrong code scope")
        r = json.loads((wd / name / "report.json").read_text(encoding="utf-8"))
        row = r["files"][0]
        expect(row["imports"] == [{"name": "«Std»", "column": 7, "line": 1}], "Wrong import span")
        expect(row["units"] == 2 and row["proofs_excluded"] == 1, "Wrong declaration count")
        errors = [d["declaration"] for d in r["findings"] if d["severity"] == "error"]
        expect(errors == ["broken"], "Hidden data error after quoted import")
        print(name, "reported the adjacent data hole and excluded the proof in all five reports")


def moves(wd: Path) -> None:
    old = wd / "Old.lean"
    new = wd / "New.lean"
    config = wd / "policy.toml"
    config.write_text('ignore=["CLR001"]\nexclude=["*Test*"]\nline_length=90\n', encoding="utf-8")
    old.write_text("def seats : Nat := sorry\n", encoding="utf-8")
    new.write_text(
        "theorem privateMark : True := sorry\ndef seats : Nat := sorry\n", encoding="utf-8"
    )
    base = ["--project-root", ".", "--config", config.name]
    run(wd, old.name, *base, "-f", "json", "-o", "before.json")
    flags = [*base, "--baseline", "before.json", "--fail-on", "error", "--min-score", "65"]
    run(wd, new.name, *flags, "--bundle", "review", expected=1)
    folder = wd / "review"
    report = json.loads((folder / "report.json").read_bytes())
    comparison = report["comparison"]
    expect(comparison["new"] == comparison["out_of_scope"] == 1, "Expected two distinct paths")
    (move,) = comparison["possible_moves"]
    expect(move["previous"]["path"] == old.name and move["previous"]["line"] == 1, "Wrong origin")
    (item,) = report["findings"]
    expect(item["line"] == 2 and move["current"] == item["fingerprint"], "Wrong destination")
    for path in folder.iterdir():
        text = path.read_text(encoding="utf-8")
        expect("privateMark" not in text and "*Test*" in text, "Check projection and policy")
    properties = json.loads((folder / "report.sarif").read_bytes())["runs"][0]["properties"]
    for k in ("policy", "gate", "comparison"):
        expect(properties[k] == report[k], f"Inconsistent {k}")
    print("Old.lean:1 to New.lean:2. The new error still fails. All five exports show the filter.")


JOURNEYS = {
    "moves": moves,
    "headers": headers,
    "records": records,
    "coursework": coursework,
    "markup": markup,
    "layout": layout,
    "decisions": decisions,
    "reports": reports,
    "repository": repository,
    "literals": literals,
    "compare": compare,
    "scope": scope,
    "arguments": arguments,
    "conditional": conditional,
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
