"""Regenerate the public rule reference from the catalog used by the evaluator."""

from pathlib import Path

from lean_assess.rules import CATALOG, DIMENSIONS


def reference() -> str:
    lines = [
        "# Rule reference",
        "",
        "Use `lean-assess rules ID` to inspect one rule and `lean-assess rules --json`",
        "to export the catalog. Confidence concerns the observation. Even an accurately",
        "identified operation can be appropriate. Review the context before changing code.",
        "The [guide](guide.md) explains the thresholds and score calculation.",
        "",
    ]
    for dimension in DIMENSIONS:
        lines.extend([f"## {dimension.title()}", ""])
        for rule in CATALOG:
            if rule.dimension == dimension:
                lines.extend(
                    [
                        f"### {rule.id} · {rule.title}",
                        "",
                        f"{rule.severity.title()} · {rule.confidence} confidence",
                        "",
                        rule.trigger,
                        "",
                        rule.advice,
                        "",
                    ]
                )
    return "\n".join(lines)


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1] / "docs" / "rules.md"
    path.write_text(reference(), encoding="utf-8")
