"""Reproduce statement boundaries and shadowed callback names with labeled program values."""

from __future__ import annotations

import argparse
import json
from collections.abc import Iterator
from itertools import product
from textwrap import indent

from .callback_families import choices, families, resumed
from .callback_sequences import actions, continuations, expressions, fallbacks, nested_terms
from .callback_wrapping import starters, wrapped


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


def _trailing() -> Iterator[tuple[str, str]]:
    """Let ordinary local declarations take precedence over arguments."""
    outer = ["Nat → True", "True → Nat", "Nat → Nat", "True → True", "Nat → True → Nat", "Bool"]
    signatures = [
        ("(z : Nat) : Nat := z", "@data"),
        ("(z : Nat) (_ok : True) : Nat := z", "@data @proof"),
        ("(_ok : True) (z : Nat) : Nat := z", "@proof @data"),
        ("(_ok : True) : Nat := 2", "@proof"),
        (": Nat → Nat\n    | 0 => 0\n    | n+1 => n", "@data"),
        (": Nat → True → Nat := fun n _ => n", "@data @proof"),
    ]
    places = [
        ("step $args", "step $def"),
        ("sumUp 1", "sumUp (q : Nat) : Nat := q + step $args\n  step $def"),
        ("sumUp 1", "step $def\n  sumUp (q : Nat) : Nat := q + step $args"),
        ("step $args + sumUp @data", "sumUp (q : Nat) : Nat := q + step $args\n  step $def"),
        ("if yes then step $args else @data", "step $def"),
        ("let n := step $args; n + @data", "step $def"),
        ("let step (n : Nat) : Nat := n + 1; step @data", "step $def"),
        (
            "choose Nat.succ + step $args",
            "choose (step : Nat → Nat) : Nat := step @data\n  step $def",
        ),
        (
            "selectValue (fun _ => 1) + step $args",
            "step $def\n  selectValue (step : True → Nat) : Nat := step @proof",
        ),
        ("let step := step $args; step + @data", "step $def"),
        ("step $args + 1", "proofMarker (n : Nat) : True := @proof\n  step $def"),
        ("step $args + 1", "step $def\n  proofMarker (n : Nat) : True := @proof"),
        (
            "step $args + 1",
            "base : Nat := 1\n  proofMarker (n : Nat) : True := @proof\n  step $def",
        ),
    ]
    for a, typ in enumerate(outer):
        for b, (dec, args) in enumerate(signatures):
            for c, (body, helper) in enumerate(places):
                name = f"trailing{a}And{b}In{c}"
                s = f"/-- Compute the selected value. -/\ndef {name} (step : {typ}) (yes : Bool) : Nat :=\n  {body}\nwhere\n  {helper}"
                yield name, s.replace("$args", args).replace("$def", dec)


def _grouping() -> Iterator[tuple[str, str]]:
    """Parentheses around functions, proof terms and partial applications."""
    heads = [
        "let proofMarker := #\n  check @data proofMarker",
        "let proofMarker := #; check @data proofMarker",
        "have proofMarker := #; check @data proofMarker",
        "check @data (#)",
        "let proofMarker := #\n  check @data proofMarker + @data",
        "let proofMarker : True := #; check @data proofMarker",
        "let proofMarker := #; check @data trivial",
    ]
    tails = [
        "cert @proof",
        "(cert) @proof",
        "@proof |> cert",
        "@proof |> (cert)",
        "@proof |> ((cert))",
        "(@proof |> cert)",
        "@proof |> (claim @proof)",
        "@proof |> ((claim @proof))",
        "@proof |> (claim (@proof))",
        "@proof |> ((claim) @proof)",
        "(claim @proof) @proof",
        "((claim @proof)) @proof",
        "cert <| @proof",
        "(cert) <| @proof",
        "(@proof |> (cert))",
        "(@proof |> (claim @proof))",
        "(@proof |> id) |> (cert)",
        "@proof |> id |> (cert)",
        "@proof |> id |> claim @proof",
        "@proof |> (id) |> ((cert))",
        "claim @proof <| @proof",
        "(claim @proof) <| @proof",
        "claim @proof @proof",
        "((cert)) <| @proof",
    ]
    for a, head in enumerate(heads):
        for b, tail in enumerate(tails):
            name = f"pipe{a}In{b}"
            yield (
                name,
                f"/-- Select the frequency. -/\ndef {name} (cert : Nat → True) (claim : Nat → Nat → True)\n    (check : Nat → True → Nat) : Nat :=\n  "
                + head.replace("#", tail),
            )


def _inline() -> Iterator[tuple[str, str]]:
    """Align subsequent statements with the first action, including inline actions."""
    forms = [
        "check <| cert @proof",
        "check <| (cert @proof)",
        "check $ cert @proof",
        "cert @proof |> check",
        "cert @proof |> (check)",
        "check <| cert <| @proof",
        "check <| (by exact cert @proof)",
        "check (@proof |> cert)",
        "check <| let x := @proof; cert x",
        "check <| if yes then cert @proof else cert @proof",
        "check (cert @proof)",
    ]
    branches = [
        ("do ", ""),
        ("do\n  ", ""),
        ("do\n  if yes then ", "\n  else return 2"),
        ("do\n  if yes then\n    ", "\n  else return 2"),
        ("do\n  try ", "\n  catch _ => return 2"),
        ("do\n  try\n    ", "\n  catch _ => return 2"),
        ("do\n  match yes with\n  | true => ", "\n  | false => return 2"),
        ("do\n  match yes with\n  | true =>\n    ", "\n  | false => return 2"),
    ]
    tails = [
        "return @data",
        "pure @data",
        "let n : Nat := @data\nreturn n",
        "let n ← (pure (@data : Nat) : IO Nat)\nreturn n",
        "IO.println (@data : Nat)\nreturn @data",
        "if yes then return @data else return 0",
    ]
    for a, form in enumerate(forms):
        for b, (start, suffix) in enumerate(branches):
            for c, tail in enumerate(tails):
                name = f"inline{a}With{b}Then{c}"
                header = f"/-- Log a successful reading. -/\ndef {name} (cert : Nat → True) (check : True → IO Unit) (yes : Bool) : IO Nat :=\n  "
                gap = len((header + start).rpartition("\n")[-1])
                yield name, header + start + form + "\n" + indent(tail, " " * gap) + suffix


def _jumps() -> Iterator[tuple[str, str]]:
    """Consume all warnings. Include a live continuation after two returning branches."""
    bodies = [
        "do\n  return 1\n  #\n  return @data",
        "do { return 1; #; return @data }",
        "do\n  return ← pure 1\n  #\n  return @data",
        "do\n  for _ in [1] do\n    break\n    #\n  return @data",
        "do\n  for _ in [1] do\n    continue\n    #\n  return @data",
        "do\n  if yes then\n    return 1\n    #\n  return @data",
        "do\n  if yes then return 0 else return 1\n  #\n  return @data",
    ]
    for size in range(1, 5):
        for mask in product("DP", repeat=size):
            domains = ["Nat" if x == "D" else "True" for x in mask]
            typ = " → ".join([*domains, "IO Unit"])
            args = ["@data" if x == "D" else "@proof" for x in mask]
            call = " ".join(["check", *args])
            for i, body in enumerate(bodies):
                name = f"stop{i}With{''.join(mask)}"
                flag = " (yes : Bool)" if "yes" in body else ""
                head = f"def {name}{flag} (check : {typ}) : IO Nat := "
                yield (
                    name,
                    (
                        "#guard_msgs (drop warning) in\n/-- Track a skipped action. -/\n"
                        + head
                        + body.replace("#", call)
                    ),
                )


CASES = {
    "jumps": _jumps,
    "starters": starters,
    "wrapped": wrapped,
    "families": families,
    "choices": choices,
    "resumed": resumed,
    "expression": expressions,
    "fallbacks": fallbacks,
    "terms": nested_terms,
    "continuation": continuations,
    "actions": actions,
    "statements": _statements,
    "pipelines": _pipelines,
    "scopes": _scopes,
    "trailing": _trailing,
    "grouping": _grouping,
    "inline": _inline,
}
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
        template = template.replace("@slot", "_item" if revision == "repair" else "@data")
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
