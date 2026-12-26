"""Compare local type dependencies with the elaborated expressions of fixed examples.

Run from a trusted checkout. Generate the Lean input with `emit`. Only
the independent Lean process evaluates it. Use `check` on its JSON lines.
No input to the checker is compiled, imported as code or sent to a shell.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections.abc import Iterable, Iterator
from pathlib import Path

from lean_assess.call_groups import Supplied
from lean_assess.model import Source
from lean_assess.proofs import project
from lean_assess.prop_types import PropNames
from tools import application_cases, branch_cases, inference_cases, number_cases

HELPERS = """def keep {α : Sort u} (n : α) : α := n
def choose (n : α) := n
def yes {α : Sort u} (n m : α) : Prop := n = m
def echo (n m : α) : Prop := n = m
def asks {α : Type} (n : Nat) (v : α) : Prop := v = v ∧ n = n
def stored {α : Sort u} (n : α) : Nat := 7
def send {α β : Type} (n : α) (m : β) : Prop := n = n ∧ m = m
def limited (v : Nat) : Nat := v
def holds {α : Type} (v : Option α) : Prop := v = v
def singleton {α : Type} (v : α) : Option α := some v
def copied (v : Nat) : Prop := v = v
def order (q : Nat) (z : Nat) : Prop := q = z
def selectFirst {α : Type} (x y : α) : α := x
def duo {α β : Type} (x : α) (_y : β) : α := x
"""

OPERANDS = """k
(k)
(k : Nat)
((k : Nat) : Nat)
id k
id (k)
@id Nat k
@id _ k
Nat.succ k
k.succ
(k).succ
Nat.succ (id k)
Nat.add k 1
Nat.sub 7 k
Nat.succ (k + 1)
k+1
1+k
k^2
2^k
3 % k
k / 2
k - k
k &&& 3
Nat.succ (k%2)
min k 7
max 2 k
show Nat from k
let x := k; x
let x : Nat := k; x
((fun z => z) k)
((fun (z : Nat) => z) k)
(if True then k else 7)
(if False then 7 else k)
(k |> id)
(id <| k)
(id k : Nat)
((k:Nat)).succ""".splitlines()
CONTEXTS = """(ARG) = 7
7 = (ARG)
Eq (ARG) 7
Eq 7 (ARG)
@Eq Nat (ARG) 7
@Eq _ (ARG) 7
Nat.succ (ARG) = 8
8 = Nat.succ (ARG)
(id (ARG)) = 7
7 = id (ARG)
@id Nat (ARG) = 7
LT.lt (ARG) 8
2 < (ARG)
Nat.lt (ARG) 8
min 7 (ARG) = 7
max (ARG) 7 = 7
some (ARG) = some 7
List.length [(ARG)] = 1
((ARG),7) = (7,7)
Nat.add (ARG) 7 = 14
(ARG) ∣ 7
decide ((ARG) ≤ 7) = true
(0 < (ARG) ∧ (ARG) ≠ 99) ∨ True
True ↔ (ARG) = 7
(let x := (ARG); x = 7)
(let x : Nat := (ARG); x = 7)
(fun (z : Nat) => z = 7) (ARG)
Nat.succ k = 8 ∧ (∀ k : Nat, (ARG) = 7)""".splitlines()
ARGUMENTS = ("k", "(k : Nat)", "(id k)", "(k + 0)", "(Nat.succ k)")
BODIES = """z = 7
7 = z
z = z
z = (7:Nat)
(7:Nat) = z
z = Nat.succ k
Nat.succ k = z
id z = 7
id z = z
True
Nat.succ z = 8
z + 1 = 8
z < 8
7 ≥ z
0 ∣ z
z ∣ 7
Nat.lt z 8
LT.lt z 8
7 = id z
let v := z; v = 7
some z = some 7
[z] = [7]
(z:Nat) = 7
@Eq Nat z z
Eq z 7
z = 7 ∧ True
z = k
k = z
(z == 7) = true
z ≍ 7""".splitlines()


def cases() -> Iterator[str]:
    """Use the same expression as a direct argument and in nested applications."""
    yield from (
        Path(__file__).with_name("operand_cases.txt").read_text(encoding="utf-8").splitlines()
    )
    for arg in OPERANDS:
        for pattern in CONTEXTS:
            yield pattern.replace("ARG", arg)
    for value in ARGUMENTS:
        for body in BODIES:
            yield f"(fun z => {body}) {value}"


def declarations(forms: list[str], helpers: str = HELPERS, *, start: int = 0) -> str:
    return helpers + "".join(
        f"def probe{i} (n : Nat) (k : Nat := n) (fixed : {form}) (proof : True) := n\n"
        for i, form in enumerate(forms, start)
    )


# At the third binder, k is index zero and n is index one. Inspect the
# expression directly, even if the pretty printer omits an inferred type.
PRELUDE = """import Lean
open Lean Elab Command
set_option linter.unusedVariables false

private def containsFirst (e : Expr) : Option Bool :=
  match e with
  | .forallE _ _ (.forallE _ _ (.forallE _ domain _ _) _) _ =>
    some (domain.hasLooseBVar 1)
  | _ => none

"""

QUERY = """run_cmd do
  for i in [:SIZE] do
    let name := ("probe" ++ toString i).toName
    let some info := (← getEnv).find? name | throwError "Missing declaration {name}"
    let some answer := containsFirst info.type | throwError "Unexpected input type for {name}"
    logInfo m!"DIGEST {i} {answer}"
"""


def fingerprint(text: str) -> str:
    return hashlib.sha256((PRELUDE + text + QUERY).encode()).hexdigest()


def emit(forms: list[str], helpers: str = HELPERS) -> str:
    text = declarations(forms, helpers)
    return (
        PRELUDE + text + QUERY.replace("SIZE", str(len(forms))).replace("DIGEST", fingerprint(text))
    )


def answers(stream: Iterable[str], digest: str, total: int) -> dict[int, bool]:
    found: dict[int, bool] = {}
    for record in stream:
        row = json.loads(record)
        if row["severity"] == "error":
            raise ValueError(f"Lean rejected the input. {row['data']}")
        if row["severity"] != "information":
            continue
        key, index, value = row["data"].split()
        if key != digest or value not in {"true", "false"}:
            raise ValueError("Unexpected result or data from a different study")
        site = int(index)
        if not 0 <= site < total or site in found:
            raise ValueError(f"Unexpected or duplicate response for case {site}")
        found[site] = value == "true"
    if len(found) != total:
        raise ValueError(f"Received {len(found)} of {total} responses")
    return found


def differences(text: str, expected: dict[int, bool]) -> Iterator[int]:
    """Require a readable signature as well as the correct inference decision."""
    scope = PropNames()
    project(Source("Domains.lean", text), props=scope)
    call = Supplied(named={"fixed": (0, 1)})
    for i, depends in sorted(expected.items()):
        decl = scope.names.public.get(f"probe{i}")
        if decl is None or [p.name for p in decl.inputs] != ["n", "k", "fixed", "proof"]:
            yield i
            continue
        remaining = call.residual(decl.inputs, explicit=False)
        wanted = ["proof"] if depends else ["n", "proof"]
        if [p.name for p in remaining] != wanted:
            yield i


def batched_differences(
    forms: list[str], helpers: str, expected: dict[int, bool], size: int = 1500
) -> Iterator[int]:
    """Keep the reader's per-file limits and Lean's original case numbers.

    The probes depend only on their common preamble. Validate the complete
    compiler response before reading independent batches of declarations.
    """
    if size <= 0:
        raise ValueError("Choose a positive batch size")
    for first in range(0, len(forms), size):
        group = forms[first : first + size]
        subset = {i: expected[i] for i in range(first, first + len(group))}
        yield from differences(declarations(group, helpers, start=first), subset)


def check(forms: list[str], stream: Iterable[str], helpers: str = HELPERS) -> bool:
    text = declarations(forms, helpers)
    key = fingerprint(text)
    expected = answers(stream, key, len(forms))
    missed = list(batched_differences(forms, helpers, expected))
    print(
        json.dumps(
            {
                "study_sha256": key,
                "expressions": len(forms),
                "dependent": sum(expected.values()),
                "mismatches": [{"expression": forms[i], "expected": expected[i]} for i in missed],
            },
            ensure_ascii=False,
        )
    )
    return not missed


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["emit", "check"])
    study = parser.add_mutually_exclusive_group()
    study.add_argument(
        "--calls", action="store_true", help="use the named, conditional and local call study"
    )
    study.add_argument(
        "--numbers", action="store_true", help="use the numeric and ordered input study"
    )
    study.add_argument(
        "--inference",
        action="store_true",
        help="use grouped binders, powers and other numeric expressions",
    )
    study.add_argument(
        "--branches",
        action="store_true",
        help="use local patterns, comparisons, collection access and do blocks",
    )
    args = parser.parse_args()
    helpers = HELPERS
    generator = cases
    if args.calls or args.numbers or args.inference or args.branches:
        helpers += application_cases.HELPERS
        generator = application_cases.cases
    if args.numbers:
        generator = number_cases.cases
    elif args.inference:
        generator = inference_cases.cases
    elif args.branches:
        generator = branch_cases.cases
    forms = list(dict.fromkeys(generator()))
    if args.action == "emit":
        print(emit(forms, helpers), end="")
        return
    try:
        if not check(forms, sys.stdin, helpers):
            raise SystemExit(1)
    except (ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
