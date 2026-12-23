"""Reproduce direct callback arguments and their expected program-only hole locations."""

from __future__ import annotations

import argparse
import json
from itertools import chain, product

# Each pair gives a proof and a data value. The expected error positions
# below are calculated while emitting the data arguments, before any scan.
REVISIONS = {
    "valid": ("trivial", "5"),
    "proof-gaps": ("sorry", "5"),
    "data-gaps": ("trivial", "sorry"),
    "both": ("sorry", "sorry"),
    "named": ("proofFlagA", "sorry"),
    "renamed": ("proofFlagB", "sorry"),
    "tactics": ("(by exact sorry)", "(by exact sorry)"),
    "proof-tactic": ("(by exact sorry)", "sorry"),
    "repair": ("(by exact sorry)", "5"),
}
# Label, callback result type and body of the enclosing program.
CONTEXTS = (
    ("direct", "Nat", "@call"),
    ("condition", "Bool", "if @call then 1 else 2"),
    ("conditionDecl", "Bool", "if h : @call then 1 else 2"),
    ("matchResult", "Nat", "match @call with\n  | 0 => 1\n  | n + 1 => n"),
    ("matchDecl", "Nat", "match h : @call with\n  | 0 => 1\n  | n + 1 => n"),
    ("discriminant", "Nat", "match @call, 1 with\n  | n, k => n + k"),
    ("pairEnd", "Nat", "match 1, @call with\n  | n, k => n + k"),
    ("identity", "Nat", "show Nat from @call"),
    ("repeated", "Nat", "(@call) + @call"),
    ("letVar", "Nat", "let n := @call\n  n + 1"),
    ("letSame", "Nat", "let op := @call\n  op + 1"),
    ("letHave", "Nat", "have op := @call\n  op + 1"),
    ("letSameInline", "Nat", "let op := @call; op + 1"),
    ("letWrapped", "Nat", "let n := @wrapped\n  n + 1"),
    ("wrapped", "Nat", "@wrapped"),
    ("inline", "Nat", "@wrapped"),
    ("groupHead", "Nat", "(op) @args"),
    ("groupTwice", "Nat", "((op)) @args"),
    ("inside", "Nat", "(fun _ : Nat => @call) 1"),
    ("compute", "Nat", "by exact @call"),
    ("tactic", "Nat", "by skip; exact @call"),
    ("tacticLet", "Nat", "by\n    let n := @call\n    exact n"),
    ("result", "Nat", "Id.run do return @call"),
    ("statements", "Nat", "Id.run do\n    pure ()\n    return @call"),
    ("task", "Nat", "Id.run do\n    let x := @call\n    return x"),
    ("action", "Id Nat", "Id.run do\n    let n ← @call\n    return n"),
    ("actionLast", "Id Nat", "Id.run do\n    pure ()\n    @call"),
    ("actionFirst", "Id Nat", "Id.run do @call"),
    (
        "counter",
        "List Nat",
        "Id.run do\n    let mut t := 0\n    for n in @call do\n      t := n + t\n    return t",
    ),
    ("negative", "Bool", "if !(@call) then 0 else 1"),
    ("number", "Nat", "if 1 == @call then 0 else 1"),
    ("nonzero", "Nat", "if @call > 1 then 0 else 1"),
    ("pair", "Nat", "(@call, 0).1"),
    ("record", "Nat", "({ fst := @call, snd := 0 } : Nat × Nat).1"),
    ("matchLambda", "Nat", "(fun | 0 => @call | n+1 => n) 1"),
    ("fallback", "Nat", "Id.run do\n    let some a := some 0 | return @call\n    return a"),
    ("recursion", "Nat", "let rec next (_x : Nat) := @call\n  next 0"),
    ("fallbackCall", "Option Nat", "Id.run do\n    let some n := @call | return 1\n    return n"),
    ("anonymous", "Nat", "(fun (op : @type) => @call) op"),
    ("grouped", "Nat", "@call"),
    ("right", "Nat", "@call"),
    ("left", "Nat", "@call"),
    ("ascii", "Nat", "@call"),
    ("multiline", "Nat", "(@call)"),
    ("exactCall", "Nat", "(show Nat from @call)"),
)


def _signature(kind: str, mask: str, result: str) -> str:
    domains = ["Nat" if role == "D" else "True" for role in mask]
    if kind == "right":
        for domain in reversed(domains):
            result = f"({domain} → ({result}))"
        return result
    if kind == "left":
        domains = [f"({x})" for x in domains]
    arrow = " -> " if kind == "ascii" else " → "
    signature = arrow.join([*domains, result])
    return f"(({signature}))" if kind == "grouped" else signature


def _declaration(context: tuple[str, str, str], mask: str, proof: str) -> tuple[str, str]:
    kind, result, body = context
    name = f"{kind}Call{mask}"
    typ = _signature(kind, mask, result)
    args = [proof if role == "P" else "@data" for role in mask]
    arguments = " ".join(args)
    indent = "  " if kind == "inline" else "    "
    wrapped = "op" + "".join("\n" + indent + arg for arg in args)
    body = body.replace("@call", "op " + arguments).replace("@wrapped", wrapped)
    body = body.replace("@args", arguments).replace("@type", typ)
    head = f"def {name} (op : {typ})"
    if proof.startswith("proof") and "P" in mask:
        head += f" ({proof} : True)"
    before = " " if kind == "inline" else "\n  "
    return name, f"{head} : Nat :={before}{body}"


def generate(revision: str) -> tuple[str, list[tuple[str, int, int]]]:
    """Produce every mask of length one to three for each context."""
    proof, value = REVISIONS[revision]
    lines: list[str] = []
    expected: list[tuple[str, int, int]] = []
    masks = chain.from_iterable(product("DP", repeat=size) for size in range(1, 4))
    for context, roles in product(CONTEXTS, masks):
        name, source = _declaration(context, "".join(roles), proof)
        lines.append("/-- Read a certified value. -/")
        for raw in source.splitlines():
            line, *chunks = raw.split("@data")
            for chunk in chunks:
                if "sorry" in value:
                    expected.append((name, len(lines) + 1, len(line) + value.index("sorry") + 1))
                line += value + chunk
            lines.append(line)
    return "\n".join(lines) + "\n", expected


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", choices=REVISIONS)
    parser.add_argument(
        "--answers",
        action="store_true",
        help="Print the expected declaration, line and column for each missing data value as JSON",
    )
    args = parser.parse_args()
    text, expected = generate(args.revision)
    print(json.dumps(expected, indent=2) + "\n" if args.answers else text, end="")


if __name__ == "__main__":
    main()
