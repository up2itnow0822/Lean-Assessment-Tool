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


# Source of the local value, its initial content, the continuation and
# the result type. Keep all hand-labeled data holes after the check.
STARTERS = [
    ("UInt8", "1", "~~~x", "UInt8"),
    ("Nat", "1", ".some x", "Option Nat"),
    ("Nat", "1", "↑x", "Int"),
    ("Fin 4", "1", "↑x", "Nat"),
    ("Nat", "1", "some x", "Option Nat"),
    ("Nat", "1", "Int.ofNat x", "Int"),
    ("Bool", "true", "!x", "Bool"),
    ("Nat", "1", "#[x]", "Array Nat"),
    ("Nat", "1", "⟨x, x⟩", "Nat × Nat"),
    ("Nat", "1", "[x]", "List Nat"),
    ("Nat", "1", "(x + 1)", "Nat"),
    ("Nat", "1", "@id Nat x", "Nat"),
    ("Nat", "1", "Id.run do return x", "Nat"),
    ("Nat", "1", "x :: []", "List Nat"),
    ("Option Nat", "none", ".none", "Option Nat"),
    ("Nat", "1", "%[x]", "List Nat"),
    ("Nat", "1", "*...<x", "Std.Rio Nat"),
    ("Nat", "1", "*...x", "Std.Rio Nat"),
    ("Nat", "1", "*...=x", "Std.Ric Nat"),
    ("Nat", "1", "*...*", "Std.Rii Nat"),
    ("Fin 5", "1", "‹Fin 5›", "Fin 5"),
    ("Nat", "1", "if x == 0 then 1 else 2", "Nat"),
    ("Nat", "1", "match x with | 0 => 0 | _ => 42", "Nat"),
    ("Nat", "1", "show Nat from x", "Nat"),
    ("Nat", "1", "let a := x; a+1", "Nat"),
    ("Nat", "1", "⟨0, Nat.zero_lt_succ x⟩", "Fin 2"),
    ("Nat", "1", "{ val := 0, isLt := Nat.zero_lt_succ x }", "Fin 2"),
    ("Nat", "1", "fun y => x+y", "Nat → Nat"),
    ("Nat", "1", "∅", "List Nat"),
    ("Nat", "1", "(· + x)", "Nat → Nat"),
    ("Nat", "1", ".ok x", "Except Nat Nat"),
    ("Nat", "1", "λ y => x+y", "Nat → Nat"),
    ("Option Nat", "some 1", "x.getD 0", "Nat"),
    ("Nat", "1", "List.range x", "List Nat"),
    ("Unit", "()", "()", "Unit"),
    ("Nat", "1", "⟨x⟩", "ULift Nat"),
    ("Nat", "1", "↑(x + 1)", "Int"),
    ("Nat", "1", "(by exact x)", "Nat"),
]


def starters() -> Iterator[tuple[str, str]]:
    """Follow each valid inner continuation with a separate action."""
    calls = ["check @proof", "check <| cert @proof", "check $ cert @proof", "cert @proof |> check"]
    for i, (typ, initial, term, result) in enumerate(STARTERS):
        start = "    " + term + "; if yes then "
        pad = " " * len(start)
        tails = [
            "return @slot",
            f"let replacement : {result} := @slot\n{pad}return replacement",
        ]
        for j, call in enumerate(calls):
            for k, tail in enumerate(tails):
                name = f"start{i}With{j}Then{k}"
                yield (
                    name,
                    (
                        f"/-- Read a checked value. -/\ndef {name} (check : True → IO Unit) (yes : Bool)\n"
                        f"    (cert : Nat → True) (_item : {result}) : IO ({result}) := do\n"
                        f"  let n : {result} :=\n"
                        f"    let x : {typ} := {initial}\n"
                        f"{start}{call}\n{pad}{tail}\n  return n"
                    ),
                )
