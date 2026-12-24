"""Exercise pull-request comparisons and project scope through the CLI."""

from __future__ import annotations

import json
from pathlib import Path

from tools.installed_cli import expect, run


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
