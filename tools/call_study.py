"""Generate checked calls, with an answer key independent of the assessment engine."""

from __future__ import annotations

import argparse
from collections.abc import Iterator
from dataclasses import dataclass, field
from itertools import product

MODES = {
    "valid": ("trivial", "2"),
    "proof": ("sorry", "2"),
    "fault": ("sorry", "sorry"),
    "edit": ("(by have priorToken : True := trivial; exact sorry)", "sorry"),
    "repair": ("(by exact sorry)", "2"),
}
Site = tuple[str, int, int]


@dataclass
class Cases:
    source: list[str] = field(default_factory=list)
    checks: list[str] = field(default_factory=list)
    values: list[Site] = field(default_factory=list)
    proofs: list[Site] = field(default_factory=list)

    def code(self, run: bool = False) -> str:
        return "\n".join(self.source + (self.checks if run else [])) + "\n"

    def body(self, name: str, body: str, proof: str, value: str) -> None:
        for line in ("  " + body).splitlines():
            current = ""
            while "@" in line:
                prefix, _, line = line.partition("@")
                current += prefix
                where = name, len(self.source) + 1, len(current) + 1
                if line[0] == "p":
                    self.proofs.append(where)
                    current += proof
                elif line[0] == "d":
                    if value == "sorry":
                        self.values.append(where)
                    current += value
                else:
                    raise ValueError("Unknown test marker")
                line = line[1:]
            self.source.append(current + line)


def _definition(mask: str) -> str:
    args = " ".join(
        f"(slot{i} : {'Nat' if role == 'D' else 'True'})" for i, role in enumerate(mask)
    )
    body = " + ".join(f"slot{i}" for i, role in enumerate(mask) if role == "D") or "0"
    return f"def verify{mask} {args} : Nat := {body}"


def _calls(mask: str) -> Iterator[tuple[str, str, int]]:
    name = "verify" + mask
    args = ["@d" if role == "D" else "@p" for role in mask]
    named = [f"(slot{i} := {arg})" for i, arg in enumerate(args)]
    terms = " ".join(args)
    total = 2 * (mask.count("D") + 1)
    yield "plain", f"{name} {terms} + @d", total
    yield "path", f"Model.{name} {terms} + @d", total
    yield "named", f"{name} " + " ".join(reversed(named)) + " + @d", total
    yield "mixed", " ".join([name, named[-1], *args[:-1]]) + " + @d", total
    yield "grouped", f"({name} {terms}) + @d", total
    prefix = " ".join([name, *args[:-1]])
    yield "backward", f"({prefix} <| {args[-1]}) + @d", total
    yield "forward", f"({args[-1]} |> {prefix}) + @d", total
    yield "shadow", f"let {name} (x : Nat) := x\n  {name} @d + @d", 4
    yield "binder", f"(fun {name} : Nat → Nat => {name} @d) Nat.succ + @d", 5
    yield "local", f"let n := {name} {terms}\n  n + @d", total


def direct(stage: str) -> Cases:
    """Use both roles at every slot in 30 signatures, each in ten calling forms."""
    proof, value = MODES[stage]
    masks = ["".join(m) for size in range(1, 5) for m in product("DP", repeat=size)]
    study = Cases(["namespace Model"])
    for mask in masks:
        study.source.extend(["/-- Compute the total weight. -/", _definition(mask)])
    study.source.extend(["end Model", "open Model", ""])
    for mask in masks:
        for kind, body, answer in _calls(mask):
            name = "visit" + kind.capitalize() + mask
            study.source.extend(
                ["/-- Use an explicit value in the total. -/", f"def {name} : Nat :="]
            )
            study.body(name, body, proof, value)
            study.checks.append(f"#guard {name} == {answer}")
    return study


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=MODES)
    parser.add_argument("--checks", action="store_true", help="include the 300 executable tests")
    args = parser.parse_args()
    if args.checks and args.stage != "valid":
        parser.error("Executable tests require complete values and proofs. Choose valid.")
    print(direct(args.stage).code(args.checks), end="")


if __name__ == "__main__":
    main()
