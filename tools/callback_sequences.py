"""Labeled Lean action blocks, pure terms and local helper calls for callback_boundaries."""

from __future__ import annotations

from collections.abc import Iterator
from textwrap import indent


def expressions() -> Iterator[tuple[str, str]]:
    """Call a callback in a pure expression inside an action sequence."""
    calls = [
        ("Nat → True → Nat", "step @data\n@proof"),
        ("Nat → True → Nat", "step\n@data @proof"),
        ("Nat → True → Nat", "step @data <|\n@proof"),
        ("Nat → True → Nat", "step @data $\n@proof"),
        ("Nat → True → Nat", "step 2\n@proof"),
        ("Nat → True → Nat", "step @data\n(@proof)"),
        ("True → Nat", "step\n@proof"),
        ("True → Nat", "step <|\n@proof"),
        ("True → Nat → Nat", "step @proof\n@data"),
        ("True → Nat → Nat", "step\n@proof @data"),
        ("True → Nat → Nat", "step @proof <|\n@data"),
        ("Nat → True → Nat → Nat", "step @data\n@proof @data"),
        ("Nat → True → Nat → Nat", "step @data @proof\n@data"),
    ]
    contexts = [
        "let get := fun (n : Nat) => #\nreturn get 1",
        "let get := λ (n : Nat) => #\nreturn get 2 + @data",
        "let n := if yes then # else 0\nreturn n",
        "let n := if yes then 0 else #\nreturn n",
        "let n := match yes with\n  | true => 1\n  | false => #\nreturn n",
        "let n := match yes with\n  | true => #\n  | false => 2\nreturn n + @data",
        "let n := if yes then (match yes with\n  | true => #\n  | false => 2) else @data\nreturn n",
        "let n := if yes then (fun (_ : Nat) => #) else id\nreturn n 2",
        "let get := fun (k : Nat) => if yes then # else k\nreturn get @data",
        "let get (k : Nat) := if yes then k else #\nreturn get @data",
        "let get : Bool → Nat\n  | true => #\n  | false => 2\nreturn get yes",
        "return if yes then # else @data",
        "return if yes then @data else #",
        "return match yes with\n  | true => #\n  | false => 2",
        "return (fun (_ : Nat) => #) 0",
        "return (if yes then # else 1)",
        "let n := #\nreturn n + @data",
        "let n := if yes then # else 2\npure n",
        "if yes then\n  let get := fun (n : Nat) => #\n  return get 3\nelse return @data",
        "if yes then\n  let v := if yes then # else 1\n  return v + @data\nelse return 2",
        "if yes then return @data\nelse\n  let get := fun (n : Nat) => #\n  return get 3",
        "match yes with\n| true =>\n  let n := if yes then # else 2\n  return n\n| false => return @data",
        "match yes with\n| true =>\n  let get := fun (n : Nat) => #\n  return get 3\n| false => return @data",
        "if yes then\n  let n := match yes with\n    | true => #\n    | false => 2\n  return n\nelse return @data",
        "let v ← pure (if yes then # else 1)\nreturn v + @data",
    ]
    for a, (typ, call) in enumerate(calls):
        for b, body in enumerate(contexts):
            name = f"pureTerm{a}At{b}"
            prefix = body.partition("#")[0].split("\n")[-1]
            pad = " " * (len(prefix) - len(prefix.lstrip()) + 2)
            text = body.replace("#", call.replace("\n", "\n" + pad))
            yield (
                name,
                f"/-- Select a certified reading. -/\ndef {name} (step : {typ}) (yes : Bool) : Nat := Id.run do\n"
                + indent(text, "  "),
            )


def continuations() -> Iterator[tuple[str, str]]:
    """Call a trailing helper from a continuation after a local binding."""
    levels = [
        "",
        " (read : True → Nat)",
        " (read : Nat → True → Nat)",
        " (read : Nat → Nat)",
        " (read : Bool)",
        " (read : Nat → True)",
    ]
    variants = [
        ("(v : Nat) (_h : True)", "v", "read @data @proof"),
        ("(v : Nat) (_h : True)", "v", "read n @proof"),
        ("(v : Nat) (_h : True)", "v", "read n <| @proof"),
        ("(_h : True) (v : Nat)", "v", "read @proof @data"),
        ("(_h : True) (v : Nat)", "v", "read @proof n"),
        ("(_h : True)", "1", "read @proof"),
        ("(v : Nat)", "v", "read @data"),
    ]
    places = [
        "let n := x + 1\n#",
        "let n := x + 1; #",
        "let n := x + 1\nlet y := n + 1\n# + y",
        "let n := x + 1\nif x == 0 then # else @data",
        "let n := x + 1\n# + @data",
        "let n := x + 1\nlet v := #\nv + @data",
        "let n := x + 1\nlet m (v : Nat) := #\nm n",
        "let n := x + 1\nlet rec m (v : Nat) := #\nm n",
        "let n := x + 1\nhave p : True := @proof\n#",
        "let n := x + 1\nhave p : True := @proof\n# + @data",
        "if x == 0 then\n  let n := x + 1\n  #\nelse @data",
        "match x with\n| 0 => @data\n| y + 1 =>\n  let n := y + 1\n  #",
        "let n := x + 1\nlet f := fun k : Nat => #\nf n",
        "Id.run do\n  let n := x + 1\n  return #",
        "let n := x + 1\nlet read := #\nread + @data",
    ]
    for a, level in enumerate(levels):
        for b, (decl, result, app) in enumerate(variants):
            for c, body in enumerate(places):
                # Without parentheses, addition would belong to the proof operand.
                term = "(" + app + ")" if "<|" in app and "# +" in body else app
                name = f"later{a}With{b}At{c}"
                source = (
                    f"/-- Compute a checked adjustment. -/\ndef {name} (x : Nat){level} : Nat :=\n"
                )
                source += indent(body.replace("#", term), "  ")
                yield name, source + f"\nwhere\n  read {decl} : Nat := {result}"


def actions() -> Iterator[tuple[str, str]]:
    """Exercise sibling actions in branches, loops and pattern fallbacks."""
    forms = [
        "check <| cert @proof",
        "check @proof",
        "check $ cert @proof",
        "cert @proof |> check",
        "check <| if yes then @proof else @proof",
        "check <| (by exact @proof)",
        "check <| match yes with\n  | true => @proof\n  | false => @proof",
        "check <| let n := @proof; cert n",
    ]
    contexts = [
        ("if yes then return 0\nelse ", ""),
        ("if yes then return 0 else ", ""),
        ("if yes then return 0\nelse if yes then ", "\nelse return 2"),
        ("if yes then return 0 else if yes then ", "\nelse return 2"),
        ("if yes then return 0 else if yes then return 1 else ", ""),
        ("if (if yes then false else true) then ", "\nelse return 1"),
        ("match yes with\n| true => return 0\n| false => ", ""),
        ("try return 2\ncatch _ => ", ""),
        ("try\n  return 2\ncatch _ => ", ""),
        ("try return 2 catch _ => ", ""),
        ("try return 2\ncatch _ =>\n  ", ""),
        ("let n ← if yes then ", "\n        else pure 0\nreturn n"),
        ("let n ← match yes with\n        | true => ", "\n        | false => pure 1\nreturn n"),
        ("let n ← do ", "\nreturn n"),
        ("let n := (do ", " : IO Nat)\nn"),
        ("let n : IO Nat := do ", "\nn"),
        ("let n := if yes then do ", "\n         else pure 0\nn"),
        ("let _ := if yes then true else false\n", ""),
        ("let n := match yes with\n  | true => 0\n  | false => 2\n", ""),
        (
            "match yes with\n| true =>\n  let n := match yes with\n    | true => 1\n    | false => 2\n  ",
            "\n| false => return 2",
        ),
        ("for _ in [1,2] do ", "\nreturn 2"),
        ("unless yes do ", "\nreturn 2"),
        ("do ", ""),
        ("let some _ := some yes | ", "\nreturn 0"),
        ("if let some _ := some yes then ", "\nelse return 0"),
        ("let some _ ← pure (some yes) | ", "\nreturn 0"),
        ("let some _ := (if yes then some yes else none) | ", "\nreturn 0"),
        ("let some _ := some yes\n  | ", "\nreturn 0"),
        ("let some _ ← pure (some yes)\n  | ", "\nreturn 0"),
        ("let mut n := 1\nn ← if yes then ", "\n    else pure 0\nreturn n"),
    ]
    tails = [
        "return @data",
        "pure @data",
        "let v : Nat := @data\nreturn v",
        "IO.println (@data : Nat)\nreturn @data",
    ]
    for a, form in enumerate(forms):
        for b, (left, right) in enumerate(contexts):
            for c, tail in enumerate(tails):
                # A loop body returns Unit. Keep the placeholder in a Nat slot.
                if c == 1 and left.startswith(("for ", "unless ")):
                    tail = "let _ : Nat := @data\npure ()"
                name = f"more{a}At{b}End{c}"
                header = f"/-- Inspect a checked reading. -/\ndef {name} (check : True → IO Unit) (cert : Nat → True) (yes : Bool) : IO Nat := do\n"
                gap = " " * len(left.rpartition("\n")[2])
                body = left + (form + "\n" + tail).replace("\n", "\n" + gap) + right
                yield name, header + indent(body, "  ")


def _fallback_sources() -> Iterator[tuple[str, str]]:
    """A pattern in the initializer owns its bars. Dedent to start a fallback."""
    for term in [
        ":= xs.map fun n => n+1",
        ":= xs.map λ n => n+2",
        ":= xs.map fun | n => n+1",
        ":= if yes then xs else none",
        ":= by exact xs",
        ":= let ys := xs; ys",
        "← do pure xs",
        "← pure xs",
        "← if yes then pure xs else pure none",
        "← do pure (xs.map fun n => n+1)",
        "← do { pure xs }",
        "← do if yes then pure xs else pure none",
        "← if yes then do pure xs else pure none",
        "← by exact (pure xs)",
    ]:
        yield term, "\n    | "
    for term in [
        ":= xs.map fun\n      | 0 => 1\n      | n+1 => n",
        ":= match yes with\n      | true => xs\n      | false => none",
        "← match yes with\n      | true => pure xs\n      | false => pure none",
        "← do\n      let ys := xs\n      pure ys",
        "← do\n      pure xs",
    ]:
        yield term, "\n  | "
    yield "← do pure xs", " | "
    yield "← do\n      pure xs", "\n    | "


def fallbacks() -> Iterator[tuple[str, str]]:
    """Pair proof and value arguments at each fallback with real work after the call."""
    calls = [
        ("True", "check @proof"),
        ("Nat", "check @data"),
        ("True", "check <| cert @proof"),
        ("True", "cert @proof |> check"),
        ("Nat → True", "check @data @proof"),
        ("True → Nat", "check @proof @data"),
        ("Nat → True", "check @data $ cert @proof"),
        ("True → Nat", "check @proof <| @data"),
    ]
    tails = [
        "return @data",
        "let v : Nat := @data\nreturn v",
        "IO.println (@data : Nat)\nreturn @data",
    ]
    for a, (term, separator) in enumerate(_fallback_sources()):
        binding = "  let some x " + term + separator
        pad = " " * len(binding.splitlines()[-1])
        for b, (typ, call) in enumerate(calls):
            for c, tail in enumerate(tails):
                name = f"missing{a}Call{b}Next{c}"
                header = (
                    f"/-- Recover a missing reading. -/\ndef {name} (xs : Option Nat) (yes : Bool)\n"
                    f"    (cert : Nat → True) (check : {typ} → IO Unit) : IO Nat := do\n"
                )
                yield name, header + binding + call + "\n" + indent(tail, pad) + "\n  return x"


def nested_terms() -> Iterator[tuple[str, str]]:
    """A semicolon can continue a term inside one statement of an action sequence."""
    calls = [
        ("True → Nat", "step\n@proof"),
        ("Nat → Nat", "step\n@data"),
        ("Nat → True → Nat", "step @data\n@proof"),
        ("True → Nat → Nat", "step @proof\n@data"),
        ("True → Nat → Nat", "step\n@proof @data"),
        ("Nat → True → Nat", "step @data <|\n@proof"),
        ("Nat → True → Nat", "step @data $\n@proof"),
        ("Nat → True → Nat → Nat", "step @data @proof\n@data"),
    ]
    expressions = [
        "let v := 1; if yes then # else v",
        "let v := 1; if yes then v else #",
        "let v := 1; match yes with\n  | true => #\n  | false => v",
        "let v := 1; match yes with\n  | true => v\n  | false => #",
        "let v := 1; let w := v+1; if yes then # else w",
        "let v := 1; have w := v; match yes with\n  | true => #\n  | false => w",
        "let v := let w := 2; w+1; if yes then # else v",
        "have v : Nat := 2; if yes then # else v",
    ]
    for a, term in enumerate(expressions):
        for b, (typ, call) in enumerate(calls):
            for c, body in enumerate(["let n := %\nreturn n+@data", "return %"]):
                name = f"pureLet{a}Using{b}At{c}"
                head = f"/-- Compute the next sample. -/\ndef {name} (step : {typ}) (yes : Bool) : Nat := Id.run do\n"
                gap = "    " if "\n" in term else "  "
                value = term.replace("#", call.replace("\n", "\n" + gap))
                yield name, head + indent(body.replace("%", value), "  ")
