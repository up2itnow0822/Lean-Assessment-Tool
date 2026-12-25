"""Compare numeral inference with and without explicit types and named arguments."""

from collections.abc import Iterator


def amounts() -> Iterator[str]:
    yield from (
        "0",
        "(0)",
        "id 0",
        "id (a := 0)",
        "id (a := 0) (α := _)",
        "id (a := 0) (α := Nat)",
        "id (α := _) (a := 0)",
        "@id _ 0",
        "@id Nat 0",
        "_root_.id 0",
        "_root_.id (a := 0)",
        "identityAlias 0",
        "identityAlias (a := 0)",
        "relay 0",
        "relay (item := 0)",
        "relayAlias 0",
        "again 0",
        "direct 0",
        "checked 0",
        "labelledAmount (balance := 0)",
        "limited 0",
        "keep 0",
        "(@keep _ 0)",
        "(keep (n := 0))",
        "stored 0",
        "@relay Nat 0",
        "id (a := (0:Nat))",
        "id (a := id (a := 0))",
        "(id 0 : Nat)",
        "(id 0 : _)",
        "(0 : Nat)",
        "(0 : _)",
        "(show Nat from 0)",
        "(show _ from 0)",
        "((fun x => x) 0)",
        "((fun x => x) (x := 0))",
        "((fun (x : Nat) => x) 0)",
        "((fun x => id x) 0)",
        "((fun x => 7) 0)",
        "(let f := fun x => x; f 0)",
        "(let f := @id; f (a := 0))",
        "(let z := 0; z)",
        "(let z : Nat := 0; z)",
        "(let z := 7; id z)",
        "1+1",
        "1-1",
        "1*1",
        "1/1",
        "1%1",
        "1^1",
        "id 0 + id 1",
        "min 0 1",
        "max 0 1",
        "selectFirst 0 1",
        "selectFirst (0:Nat) 1",
        "duo 0 (1:Nat)",
        "duo (0:Nat) 1",
        "Nat.zero",
        "Nat.succ 0",
        "(0 |> id)",
        "(id <| 0)",
        "(id $ 0)",
        "(if True then 0 else 1)",
        "(if True then id (a := 0) else 1)",
        "(if True then 0 else (1:Nat))",
    )


def expressions() -> Iterator[str]:
    for v in amounts():
        for pattern in [
            "(if False then {} else k) = 7",
            "(if True then k else {}) = 7",
            "7 = (if True then {} else k)",
            "@Eq Nat (if True then {} else k) 7",
            "(if True then (if False then {} else 1) else k) = 7",
            "Eq ({}) k",
            "Eq k ({})",
            "yes ({}) k",
            "paired (left := {}) (right := k)",
            "paired (right := k) (left := {})",
            "selectFirst ({}) k = 7",
            "[{}, k] = []",
            "#[{}, k] = #[]",
            "({}) ∣ k",
            "((fun v => v = {}) k)",
            "((fun v => {} = v) k)",
            "(let f v := v = {}; f (v := k))",
            "(let f := fun v => yes v ({}); f k)",
            "(let f := fun v => yes ({}) v; f (v := k))",
            "((fun z => z) (if True then {} else k)) = 7",
        ]:
            yield pattern.format(v)


def forwarded() -> Iterator[str]:
    for v in [
        "v",
        "id v",
        "id (a := v)",
        "keep v",
        "relay (item := v)",
        "limited v",
        "(v : Nat)",
        "(v+1)",
        "(if True then 0 else v)",
        "(if True then id (a := 0) else v)",
        "(if True then v else 0)",
        "id (id v)",
    ]:
        for kind in ["{} = 7", "yes {} 7", "Eq {} 7", "7 = {}", "yes 7 {}", "Eq 7 {}"]:
            body = kind.format("(" + v + ")")
            yield from _calls(body)


def _calls(body: str) -> Iterator[str]:
    for head in [
        f"(fun v => {body}) ",
        f"(let f := fun v => {body}; f ",
        f"(let f v := {body}; f ",
        f"(let f := fun v => {body}; let g := f; g ",
    ]:
        for arg in ["k", "(v := k)", "(v := (k))", "(v := id k)"]:
            yield head + arg + (")" if head.startswith("(let") else "")


def ordered() -> Iterator[str]:
    for v in [
        "x = y",
        "y = x",
        "yes x y",
        "yes y x",
        "paired (right := y) (left := x)",
        "id x = y",
        "x = id y",
        "id x = id y",
        "x = 7",
        "7 = x",
        "y = 7",
        "7 = y",
        "x < y",
        "x + y = 7",
        "y + x = 7",
    ]:
        for x in ["k", "0", "(0:Nat)", "id (a := 0)", "limited 0"]:
            for y in ["k", "0", "(0:Nat)", "id (a := 0)", "limited 0"]:
                if "k" not in (x, y):
                    continue
                for args in [
                    f"({x}) ({y})",
                    f"(x := {x}) ({y})",
                    f"(y := {y}) ({x})",
                    f"(y := {y}) (x := {x})",
                ]:
                    yield f"(let check := fun x y => {v}; check {args})"
                    yield f"(fun x y => {v}) {args}"


def cases() -> Iterator[str]:
    """Generate the same expressions in a fixed order in every checkout."""
    yield from expressions()
    yield from forwarded()
    yield from ordered()
