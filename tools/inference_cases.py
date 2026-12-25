"""Compare numeric result types under different operators and binders.

Each generated term is a domain in the signature of a Lean function.
The conditional examples differ only in how one branch gets its type.
The compiler decides whether the other branch can still contribute the
type of k, which carries a reference to its default value.
"""

from collections.abc import Iterator
from itertools import product


def number() -> Iterator[str]:
    for name in ["x", "(x)", "(x : _)", "(x : Nat)", "(x : (_))", "(x : (Nat))"]:
        for result in ["x", "id x", "id (a := x)", "(x:Nat)", "7", "x + 1"]:
            for form in [
                "((fun {n} => {r}) 7)",
                "(let f {n} := {r}; f 7)",
                "(let f := fun {n} => {r}; f (x := 7))",
            ]:
                yield form.format(n=name, r=result)
    yield from operations()
    yield from wrappers()
    yield from grouped_results()


def operations() -> Iterator[str]:
    for first, last in product(["7", "(7 : Nat)", "(id 7)", "Nat.zero"], repeat=2):
        for op in [
            "^",
            "+",
            "-",
            "*",
            "/",
            "%",
            "<<<",
            ">>>",
            "&&&",
            "|||",
            "^^^",
            "+ 0 ^",
            "^ 1 +",
        ]:
            yield f"({first} {op} {last})"
        yield f"(match true with | true => {first} | false => {last})"
        yield f"(match true with | _ => {first})"
        yield f"(if True then {first} else {last})"
        yield f"(ite True {first} {last})"
        yield f"(cond true {first} {last})"
        yield f"min {first} {last}"
        yield f"max {first} {last}"


def wrappers() -> Iterator[str]:
    for x in [
        "7",
        "(7 : Nat)",
        "Nat.zero",
        "Nat.succ 6",
        "limited 7",
        "@id Nat 7",
        "id 7",
        "(7+0)",
        "(7:_)",
        "(show Nat from 7)",
    ]:
        for form in [
            "(by exact {})",
            "(by exact ({}))",
            "(by first | exact {} | exact 5)",
            "(by refine {})",
            "(by exact id {})",
            "(by let val := {}; exact val)",
            "(by have val := {}; exact val)",
            "(by exact {} : Nat)",
            "(let val : _ := {}; val)",
            "(let val := {}; val)",
            "(let val : Nat := {}; val)",
            "(show _ from {})",
            "(let f := @id; f {})",
            "(id <| {})",
            "({} |> id)",
            "(id $ {})",
            "(id (a := {}))",
            "(id (α := _) {})",
            "(show Nat from {})",
            "(@id _ {})",
            "(7 ^ {})",
            "({} ^ (1 : Nat))",
            "(match (true,0) with | (_ , _) => {})",
        ]:
            yield form.format("(" + x + ")")


def grouped_results() -> Iterator[str]:
    for n in ["7", "(7 : Nat)"]:
        for name in [
            "(x y)",
            "(x y : _)",
            "(x y : Nat)",
            "(x) (y)",
            "(x : Nat) y",
            "x (y : Nat)",
            "(x : _) (y : Nat)",
        ]:
            for body in ["x", "y", "x + y", "selectFirst x y", "id x"]:
                yield f"((fun {name} => {body}) (y := 7) {n})"
    yield from [
        "(id (7))",
        "(7|>id)",
        "(by exact 7)",
        "(by exact 7 : Nat)",
        "(match true with | true => 7 | false => 3)",
        "(match true with | _ => (7:Nat))",
        "(let x := 7; let f := fun (z) => z; f x)",
        "(let x := 7; let f := fun (x : Nat) => x; f 7)",
        "(7 |>.add 2)",
        "(Nat.add 7 0)",
        "(7 + 0 : _)",
        "(OfNat.ofNat 7)",
        "(OfNat.ofNat (α := Nat) 7)",
        "(7 : Nat) + 0",
        "(Id.run do return 7)",
        "(show _ by exact 7)",
    ]


def flex() -> Iterator[str]:
    for v in dict.fromkeys(number()):
        yield f"(if True then {v} else k) = 7"


def grouped() -> Iterator[str]:
    for name in ["x", "(x)", "(x : _)", "(x : Nat)", "(x : (_))", "(x : (Nat))"]:
        for expr in ["x", "id x", "(x : Nat)", "x + 1", "(if True then x else 7)", "(by exact x)"]:
            for body in [f"{expr} = 7", f"7 = {expr}", f"yes ({expr}) 7", f"Eq 7 ({expr})"]:
                for form in [
                    "(fun {n} => {r}) k",
                    "(let f {n} := {r}; f k)",
                    "(let f := fun {n} => {r}; f (x := k))",
                ]:
                    yield form.format(n=name, r=body)


def context() -> Iterator[str]:
    for term in [
        "(by exact k)",
        "(by exact id k)",
        "(match true with | _ => k)",
        "(match true with | true => k | false => 7)",
        "(match true with | true => 7 | false => k)",
        "(match true with | true => (7:Nat) | false => k)",
        "(if True then k else 7)",
        "(if True then (7:Nat) else k)",
        "(let f (v : _) := v; f k)",
        "(k ^ (1:Nat))",
        "(k ^ 1)",
        "(7 ^ k)",
        "(k + 7)",
        "(k:Nat)",
        "(show _ from k)",
    ]:
        for form in [
            "{} = 7",
            "7 = {}",
            "yes {} 7",
            "yes 7 {}",
            "Eq {} 7",
            "@Eq Nat {} 7",
            "(if True then {} else 7) = 7",
            "limited {} = 7",
            "Nat.succ {} = 8",
        ]:
            yield form.format(term)


def expressions() -> Iterator[str]:
    vs = ["7", "(7 : Nat)", "(id 7)", "Nat.zero", "(by exact 7)", "(match true with | _ => 7)"]
    for x, y in product(vs, repeat=2):
        for form in [
            "X + Y",
            "X ^ Y",
            "X ^ 0 + Y",
            "X + Y ^ 0",
            "(X + 0) + Y",
            "X * 2 + Y",
            "X + 2 * Y",
            "X + 2 + Y",
            "X + 2 ^ Y",
            "X ^ 2 * Y",
            "X * 2 ^ Y",
            "X ^ 2 ^ Y",
            "X <<< Y",
            "X >>> Y",
            "X ^ Y + 1",
            "(X <<< 1) + Y",
            "X + (Y <<< 1)",
            "((fun (m n) => m + n) X Y)",
            "((fun (m : _) (n : _) => m + n) X Y)",
            "(let f m n := m + n; f X Y)",
            "((fun (m : Nat) n => m + n) X Y)",
            "((fun m (n : Nat) => m + n) X Y)",
            "((fun (m n : Nat) => m + n) X Y)",
        ]:
            yield "(if True then (" + form.replace("X", x).replace("Y", y) + ") else k) = 7"


def result_hints() -> Iterator[str]:
    for x in ["7", "(7 : Nat)", "(id 7)", "Nat.zero", "(limited 7)", "(by exact 7)"]:
        for op in [
            "(id {x})",
            "(Id.run (pure {x}))",
            "(Id.run do return {x})",
            "(OfNat.ofNat {x})",
            "(OfNat.ofNat (α := Nat) {x})",
            "({x} |>.add 2)",
            "({x}.add 2)",
            "(Nat.add {x} 2)",
            "(by exact {x})",
            "(show _ by exact {x})",
            "((fun x => by exact x) {x})",
            "(let n := {x}; by exact n)",
            "((fun _ => ({x})) (1 : Nat))",
            "((fun y => {x}) 7)",
            "(let f (v:Nat) := {x}; f 7)",
            "(let f v := {x}; f 7)",
        ]:
            # Field notation requires a receiver type before tactics run.
            method = ".add" in op and not op.startswith("(Nat.")
            if method and (x.startswith("(by") or (x == "7" and "{x}.add" in op)):
                continue
            yield "(if True then " + op.format(x=x) + " else k) = 7"


def tactics() -> Iterator[str]:
    for x in ["x", "(x)", "(x : _)", "(x : Nat)"]:
        for body in [
            "(by exact x) = 7",
            "yes (by exact x) 7",
            "(by exact x) = (7:Nat)",
            "7 = (by exact x)",
            "True",
            "7 = 7",
            "(by exact x) = x",
            "(by exact x) = id x",
            "x = (by exact 7)",
            "(if True then (by exact x) else 7) = 7",
            "(if True then 7 else (by exact x)) = 7",
            "(if True then (7:Nat) else (by exact x)) = 7",
        ]:
            for context in [
                "(fun {n} => {b}) k",
                "(let f {n} := {b}; f k)",
                "(let f := fun {n} => {b}; f k)",
            ]:
                yield context.format(n=x, b=body)


def action_operands() -> Iterator[str]:
    for x, y, z in product(["7", "(7:Nat)", "(by exact 7)"], repeat=3):
        for tree in [
            "X ^ Y + Z",
            "X + Y ^ Z",
            "X * Y ^ Z",
            "(X ^ Y) + Z",
            "X ^ (Y + Z)",
            "X + (Y ^ Z)",
            "X + Y + Z",
            "X ^ Y ^ Z",
            "X <<< Y + Z",
            "(X ^ Y) * (Z + 1)",
            "X &&& Y ^ Z",
            "X ^ Y + (Z:Nat)",
        ]:
            yield (
                "(if True then ("
                + tree.replace("X", x).replace("Y", y).replace("Z", z)
                + ") else k) = 7"
            )


def lambda_operands() -> Iterator[str]:
    for binders in ["x y", "(x) (y)", "(x y : _)", "(x : Nat) y", "x (y : Nat)", "(x y : Nat)"]:
        for body in [
            "x + y",
            "x ^ y",
            "x + 1",
            "1 + x",
            "x + (1 : Nat)",
            "id (x + y)",
            "x + y + 1",
            "(x + y : Nat)",
            "x + (y : Nat)",
            "x + id y",
            "x ^ (1 : Nat)",
            "x &&& y",
            "x",
            "id y",
        ]:
            for call in ["X Y", "(x := X) Y", "(y := Y) (x := X)"]:
                for x, y in product(["7", "(7:Nat)"], repeat=2):
                    expr = (
                        f"((fun {binders} => {body}) " + call.replace("X", x).replace("Y", y) + ")"
                    )
                    yield f"(if True then {expr} else k) = 7"


def syntax_operands() -> Iterator[str]:
    for x in [
        "7",
        "(7:Nat)",
        "(by exact 7)",
        "(match true with | _ => 7)",
        "(if True then 7 else 0)",
        "(id 7)",
    ]:
        for op in [
            ".add 2",
            ".succ",
            " |> Nat.succ",
            " |>.succ",
            " |>.add 2",
            " |> Nat.add 2",
            "+ 1",
            " ^ 1",
            " <<< 1",
            " &&& 1",
        ]:
            if x.startswith("(by") and "." in op and "Nat." not in op:
                continue
            yield f"(if True then (({x}){op}) else k) = 7"
        for fn in [
            "Id.run do return X",
            "Id.run (pure X)",
            "Id.run (return X)",
            "OfNat.ofNat X",
            "(by exact X)",
            "(show Nat from X)",
            "(show _ from X)",
            "(show _ by exact X)",
            "(let y := X; y.succ)",
            "(id X)",
            "(id (α := _) X)",
            "(id (α := Nat) X)",
            "(by let a : Nat := X; exact a)",
            "(by exact X : Nat)",
        ]:
            if x.startswith("(by") and "y.succ" in fn:
                continue
            yield "(if True then (" + fn.replace("X", x) + ") else k) = 7"


def _groups() -> Iterator[str]:
    yield from flex()
    yield from grouped()
    yield from context()
    yield from expressions()
    yield from result_hints()
    yield from tactics()
    yield from action_operands()
    yield from syntax_operands()
    yield from lambda_operands()


def cases() -> Iterator[str]:
    """Preserve compiler probe numbers when different groups share an example."""
    yield from dict.fromkeys(_groups())
