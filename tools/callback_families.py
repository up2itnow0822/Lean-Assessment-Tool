"""Paired data and proof inputs in calls to callbacks. See tools.callback_boundaries."""

from __future__ import annotations

from collections.abc import Iterator
from textwrap import indent

# Each entry pairs a written declaration with the arguments for its use as a type.
SINGLE = [
    ("def # (n : Nat) : Prop := n = 0", " 0"),
    ("def # (n : Nat) (k : Nat := 0) : Prop := n = k", " 0"),
    ("def # (n : Nat) (k := 0) : Prop := n = k", " 0"),
    ("def # (n : Nat) (k : optParam Nat 1) : Prop := n = k", " 1"),
    ("def # (n : Nat) (k := 0) : Prop := n = k", " 2 2"),
    ("def # : Nat → Prop := fun n => n = 0", " 0"),
    ("def # n := n = 0", " 0"),
    ("def # := fun n : Nat => n = 0", " 0"),
    ("abbrev # := (fun (n : Nat) => n = 0)", " 0"),
]
DOUBLE = [
    ("def # (n m : Nat) : Prop := n = m", " 2 2"),
    ("def # : Nat → (Nat → Prop) := fun n m => n = m", " 1 1"),
    ("def # : ((Nat → ((Nat → Prop)))) := fun n m => n = m", " 1 1"),
    ("def # (n : Nat) : Nat → Prop := fun m => m = n", " 2 2"),
    ("def # (n m : Nat) (k := 0) : Prop := n = m+k", " 1 1"),
    ("def # (n := 0) (m : Nat) : Prop := n = m", " 1 1"),
    ("def # : ∀ _x _y : Nat, Prop := fun x y => x = y", " 1 1"),
    ("def # : ∀ (_x _y : Nat), Prop := fun x y => x = y", " 1 1"),
    ("def # := fun x : Nat => fun y : Nat => x = y", " 1 1"),
]
CLOSED = [
    ("abbrev # := Nat", ""),
    ("def # := Nat", ""),
    ("abbrev # := (UInt16)", ""),
    ("abbrev # := List Nat", ""),
    ("abbrev # := Option (List Nat)", ""),
    ("abbrev # := Vector Nat 2", ""),
    ("abbrev # := Entry", ""),
    ("def # : Type := Nat", ""),
    ("structure # where\n  code : Nat", ""),
]
PARAMETRIC = [
    ("structure # (n : Nat) where\n  code : Nat", " 3"),
    ("abbrev # := Fin", " 3"),
    ("abbrev # := Vector Nat", " 3"),
    ("abbrev # (n : Nat) := Fin n", " 3"),
    ("abbrev # := List", " Nat"),
    ("abbrev # := Prod Nat", " (Option Nat)"),
    ("def # := fun i => Fin (i+1)", " 3"),
]


def _overloads() -> Iterator[tuple[tuple[str, str], tuple[str, str]]]:
    for types, predicates in [(CLOSED, SINGLE + DOUBLE), (PARAMETRIC, DOUBLE)]:
        for item in types:
            for test in predicates:
                yield item, test


def families() -> Iterator[tuple[str, str]]:
    """Swap opened and root names. Reverse program and proof positions together."""
    opened = ["/-- The stock code. -/\nabbrev Entry := Nat", "namespace Warehouse"]
    root = []
    calls = []
    for i, ((data, datum), (pred, proof)) in enumerate(_overloads()):
        for j, (outside, inside) in enumerate([(data, pred), (pred, data)]):
            label = f"Product{i}At{j}"
            name = f"read{i}From{j}"
            opened.append("/-- Stock entry. -/\n" + outside.replace("#", label))
            root.append("/-- Stock entry. -/\n" + inside.replace("#", label))
            kind = label + datum
            check = label + proof
            typ = f"{kind} → {check}" if j else f"{check} → {kind}"
            args = "@slot @proof" if j else "@proof @slot"
            text = (
                f"/-- Review one product. -/\ndef {name} (_item : {kind})\n"
                f"    (read : {typ} → Nat) : Nat :=\n  read {args}"
            )
            calls.append((name, text))
    yield "", "\n".join([*opened, "end Warehouse", "open Warehouse", *root])
    yield from calls


def choices() -> Iterator[tuple[str, str]]:
    """Tactic names are ordinary data names when they are used as arguments."""
    labels = ["first", "solve", "first_par", "attempt_all", "attempt_all_par", "candidate"]
    values = [
        ":= #",
        ":= by exact #",
        ":= by first | exact #",
        "← pure #",
        "← do pure #",
        ":= if yes then none else #",
        ":= let v := #; v",
    ]
    for i, label in enumerate(labels):
        for j, expr in enumerate(values):
            for k, term in enumerate(["@proof", "<| cert @proof", "$ cert @proof"]):
                name = f"check{i}Using{j}Via{k}"
                header = (
                    f"/-- Log a missing value. -/\ndef {name} ({label} : Option Nat) (yes : Bool)\n"
                    "    (check : True → IO Unit) (cert : Nat → True) : IO Nat := do\n"
                )
                binding = "  let some x " + expr.replace("#", label)
                yield (
                    name,
                    header + binding + f"\n    | check {term}\n      return @data\n  return x",
                )


def resumed() -> Iterator[tuple[str, str]]:
    """Return an unfinished value after a complete nested initializer."""
    entries = [
        "let v := 1\nv+1",
        "have v : Nat := 1\nv+1",
        "let v := 1; v+1",
        "let v := 1\nlet w := v+1\nw+1",
        "let v :=\n  let w := 1\n  w+1\nv+1",
        "let v := 1\nlet w := v+1; w+1",
        "let v := 1; let w := v+1; w+1",
        "let v := let w := 1; w+1\nv+1",
    ]
    calls = ["check @proof", "check <| cert @proof", "check $ cert @proof", "cert @proof |> check"]
    after = [
        "return @data",
        "let v : Nat := @data\nreturn v",
        "IO.println (@data : Nat)\nreturn @data",
    ]
    for i, entry in enumerate(entries):
        start = "  let n :=\n" + indent(entry, "    ") + "; if yes then "
        pad = " " * len(start.splitlines()[-1])
        for j, call in enumerate(calls):
            for k, tail in enumerate(after):
                name = f"resume{i}By{j}Using{k}"
                header = (
                    f"/-- Finish processing. -/\ndef {name} (check : True → IO Unit)\n"
                    "    (cert : Nat → True) (yes : Bool) : IO Nat := do\n"
                )
                yield name, header + start + call + "\n" + indent(tail, pad) + "\n  return n"
