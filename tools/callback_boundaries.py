"""Reproduce statement boundaries and shadowed callback names with labeled program values."""

from __future__ import annotations

import argparse
import json
from collections.abc import Iterator
from textwrap import indent


def _statements() -> Iterator[tuple[str, str]]:
    """Apply a checked action in 20 different statement contexts."""
    variants = [
        "check (cert @proof)",
        "check <| cert @proof",
        "check $ cert @proof",
        "cert @proof |> check",
        "check <| cert (load @proof)",
        "check <| by exact cert @proof",
        "check <| (by exact cert @proof)",
        "check <| cert <| load @proof",
        "check <| let a := @proof; cert a",
        "check <|\n  cert @proof",
        "check\n  (cert @proof)",
        "check <| by\n  exact cert @proof",
        "check <| match yes with\n  | true => cert @proof\n  | false => cert @proof",
        "check <| if yes then cert @proof else cert @proof",
        "check <| show True from cert @proof",
    ]
    places = [
        "#\nreturn @data",
        "#\npure @data",
        "#\nlet count : Nat := @data\nreturn count",
        "#\nlet _ ← (pure (@data : Nat) : IO Nat)\nreturn @data",
        "#\nIO.println (@data : Nat)\nreturn @data",
        "#\nif yes then return @data else return 2",
        "#\nmatch yes with\n| true => return @data\n| false => return @data",
        "if yes then\n  #\n  return @data\nelse return @data",
        "if yes then return @data\nelse\n  #\n  return @data",
        "match yes with\n| true =>\n  #\n  return @data\n| false => return @data",
        "for _ in [1, 2] do\n  #\n  IO.println (@data : Nat)\nreturn @data",
        "try\n  #\n  return @data\ncatch _ => return @data",
        "let _ := (fun () => 1)\n#\nreturn @data",
        "let count ← do\n  #\n  pure (@data : Nat)\nreturn count + @data",
        "let f (x : Nat) : IO Nat := do\n  #\n  return @data\nf @data",
        "if yes then\n  if yes then\n    #\n    return @data\n  else return @data\nelse return @data",
        "unless yes do\n  #\n  IO.println (@data : Nat)\nreturn @data",
        "let some _ := some yes | return @data\n#\nreturn @data",
        "IO.println (@data : Nat)\n#\ncheck (cert @proof)\nreturn @data",
        "let read : IO Nat := do\n  #\n  let t := @data\n  return t\nreturn (← read) + @data",
    ]
    for a, action in enumerate(variants):
        for b, place in enumerate(places):
            name = f"procedure{a}In{b}"
            defn = f"/-- Protect a measured output. -/\ndef {name} (check : True → IO Unit) (cert : Nat → True) (yes : Bool) (load : Nat → Nat) : IO Nat := do\n"
            prefix = place.partition("#")[0].split("\n")[-1]
            body = place.replace("#", action.replace("\n", "\n" + prefix))
            yield name, defn + indent(body, "  ")


def _pipelines() -> Iterator[tuple[str, str]]:
    """Feed a proof into a value-producing function, then use the result."""
    prefixes = [
        "trivial",
        "(trivial)",
        "True.intro",
        "cert @proof",
        "(cert @proof)",
        "cert (load @proof)",
        "(by exact cert @proof : True)",
        "(cert <| @proof)",
        "@proof |> cert",
        "(cert\n    @proof)",
    ]
    forms = [
        "@input |> compute @data",
        "(@input |> compute @data)",
        "((@input |> compute @data))",
        "@input |> (compute @data)",
        "@input |> compute (load @data)",
        "(@input |> compute @data) + @data",
        "@input |> compute (by exact @data)",
    ]
    places = [
        "let value := #\n  value + @data",
        "have value := #\n  value + @data",
        "let value : Nat := #\n  value + @data",
        "let rec value : Nat := #\n  value + @data",
        "let value := #; value + @data",
        "let value := #\n  value",
    ]
    for a, prefix in enumerate(prefixes):
        for b, form in enumerate(forms):
            for c, place in enumerate(places):
                name = f"forward{a}By{b}In{c}"
                defn = f"/-- Retain a missing program input. -/\ndef {name} (compute : Nat → True → Nat) (cert : Nat → True) (load : Nat → Nat) : Nat :=\n  "
                yield name, defn + place.replace("#", form.replace("@input", prefix))


def _scopes() -> Iterator[tuple[str, str]]:
    """Give a local function the same name as an enclosing callback."""
    roles = [
        ("Nat", "@data"),
        ("True", "@proof"),
        ("Nat → True", "@data @proof"),
        ("True → Nat", "@proof @data"),
        ("Nat → True → Nat", "@data @proof @data"),
    ]
    patterns = [
        "let rec step @params : Nat := @result,\n          base : Nat := 2\n  step @args + base",
        "let rec base : Nat := 2,\n          step @params : Nat := @result\n  step @args + base",
        "let rec step @params : Nat := @result,\n          total : Nat := step @args\n  step @args + total",
        "let rec total : Nat := step @args,\n          step @params : Nat := @result\n  step @args + total",
        "let rec step @params : Nat := @result\n  step @args",
        "let rec step @params : Nat := @result; step @args",
        "let step @params : Nat := @result\n  step @args",
        "let step : @type → Nat := fun @params => @result\n  step @args",
        "let rec base : Nat := 2,\n          step @params : Nat := @result,\n          total : Nat := step @args + base\n  total + step @args",
        "if yes then\n    let rec base : Nat := 2,\n            step @params : Nat := @result\n    step @args + base\n  else step @outer",
        "match yes with\n  | true =>\n    let rec base : Nat := 2,\n            step @params : Nat := @result\n    step @args + base\n  | false => step @outer",
        "let x := (let rec step @params : Nat := @result; step @args)\n  step @outer + x",
    ]
    for a, (typ, outer) in enumerate(roles):
        for b, (func, inner) in enumerate(roles):
            for c, body in enumerate(patterns):
                name = f"scoped{a}By{b}In{c}"
                types = func.split(" → ")
                params = " ".join(f"(x{i} : {r})" for i, r in enumerate(types))
                value = " + ".join(
                    [f"x{i}" for i, r in enumerate(types) if r == "Nat"] + ["original"]
                )
                defn = f"/-- Preserve executable uses of a local name. -/\ndef {name} (step : {typ} → Nat) (yes : Bool) : Nat :=\n  let original := step {outer}\n  "
                yield (
                    name,
                    defn
                    + body.replace("@params", params)
                    .replace("@result", value)
                    .replace("@args", inner)
                    .replace("@outer", outer)
                    .replace("@type", func),
                )


CASES = {"statements": _statements, "pipelines": _pipelines, "scopes": _scopes}
REVISIONS = {
    "both": ("sorry", "sorry"),
    "proof-tactic": ("(by exact sorry)", "sorry"),
    "repair": ("sorry", "2"),
}


def generate(case: str, revision: str) -> tuple[str, list[tuple[str, int, int]]]:
    """Label only program placeholders, before either engine runs."""
    proof, value = REVISIONS[revision]
    lines: list[str] = []
    expected: list[tuple[str, int, int]] = []
    for name, template in CASES[case]():
        for raw in template.replace("@proof", proof).splitlines():
            line, *chunks = raw.split("@data")
            for chunk in chunks:
                if value == "sorry":
                    expected.append((name, len(lines) + 1, len(line) + 1))
                line += value + chunk
            lines.append(line)
    return "\n".join(lines) + "\n", expected


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("revision", choices=REVISIONS)
    parser.add_argument(
        "--answers", action="store_true", help="Print the expected program locations as JSON"
    )
    args = parser.parse_args()
    text, expected = generate(args.case, args.revision)
    print(json.dumps(expected, indent=2) + "\n" if args.answers else text, end="")


if __name__ == "__main__":
    main()
