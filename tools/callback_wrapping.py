"""Test Lean let initializers continued across different indentation levels."""

from __future__ import annotations

from collections.abc import Iterator

# Each initializer extends beyond its first line. The following semicolon
# belongs to the *inner* let even if its value wraps left of the let.
INITIALIZERS = [
    "1 +\n2",
    "1\n+ 2",
    "2 *\n3",
    "2\n* 3",
    "3 -\n1",
    "5 %\n3",
    "4 /\n2",
    "2 ^\n3",
    "3 >>>\n1",
    "2 <<<\n1",
    "1 &&&\n2",
    "2 |||\n3",
    "4 ^^^\n1",
    "id <|\n2",
    "2 |>\nid",
    "2\n|> id",
    "id $\n2",
    "2\n|> (fun x => x+1)",
    "if\nb then 1 else 0",
    "if b\nthen 1 else 0",
    "if b then\n1 else 0",
    "if b then 1\nelse 0",
    "if b then 1 else\n0",
    "match\nb with | true => 9 | false => 3",
    "match b\nwith | true => 9 | false => 3",
    "match b with\n| true => 9 | false => 3",
    "if b &&\nb then 1 else 0",
    "if b\n&& b then 1 else 0",
    "if 1 ==\n1 then 1 else 0",
    "if 1\n== 1 then 1 else 0",
    "3 +\n2 +\n1",
    "id\n<| 3",
    "2\n^ 3",
    "id\n$ 2",
    "show Nat from\n1",
    "show\nNat from 1",
    "if let some _ := some b\nthen 1 else 0",
    "1\n- 0",
    "1\n/ 1",
    "1 +\n(if b then 1 else 0)",
]


def wrapped() -> Iterator[tuple[str, str]]:
    """Leave exactly one program hole on each side of a proof-only revision."""
    calls = [
        ("Nat → True", "@data", "@proof"),
        ("True → Nat", "@proof", "@data"),
        ("Nat → True", "@data <|", "@proof"),
        ("True → Nat", "@proof $", "@data"),
    ]
    for width in (2, 4, 8):
        # An if-let pattern requires deeper indentation after the assignment.
        examples = INITIALIZERS + (["if let some _ :=\nsome b then 1 else 0"] if width == 8 else [])
        for i, expr in enumerate(examples):
            term = expr.replace("\n", "\n" + " " * width)
            padding = " " * max(width + 2, 6)
            for j, (typ, first, second) in enumerate(calls):
                name = f"wrap{width}With{i}Then{j}"
                code = (
                    f"/-- Select a checked reading. -/\n"
                    f"def {name} (step : {typ} → Nat) (b : Bool) : Nat := Id.run do\n"
                    f"  let n := let v := {term}; if b then step {first}\n"
                    f"{padding}{second} else v\n"
                    "  return n"
                )
                yield name, code
