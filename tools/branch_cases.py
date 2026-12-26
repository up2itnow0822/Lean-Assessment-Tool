"""Vary one source of type information at a time in dependent Lean signatures.

Each case supplies the type of a later parameter. The study reads the
compiler's own expression to learn whether that type still refers to n,
the initializer of k. All forms are original and closed under the study
preamble. No predictions from the assessor are used as labels.
"""

from collections.abc import Iterator
from itertools import product


def patterns() -> Iterator[str]:
    subjects = [
        "k",
        "(k : Nat)",
        "(id k)",
        "(k+1)",
        "(Nat.succ k)",
        "(show Nat from k)",
        "(id (α := Nat) k)",
    ]
    branches = [
        "match {subject} with | m => {value}",
        "match {subject} with | 0 => 8 | m => {value}",
        "match some {subject} with | some m => {value} | none => 8",
        "match [{subject}] with | m::_ => {value} | _ => 8",
        "match ({subject},7) with | (m,_) => {value}",
        "match PLift.up {subject} with | ⟨m⟩ => {value}",
        "match Option.some {subject} with | .some m => {value} | .none => 8",
        "match {subject},7 with | m,_ => {value}",
        "match h : {subject} with | m => {value}",
        "if let some m := some {subject} then {value} else 8",
        "match (some {subject} : Option Nat) with | some m => {value} | none => 8",
        "match ({subject},7) with | (_,m) => {value}",
        "match {subject} with | (m:Nat) => {value}",
    ]
    bodies = ["8", "m", "id m", "m + 1", "(m : Nat)"]
    contexts = [
        "({branch}) = 7",
        "7 = ({branch})",
        "Nat.succ ({branch}) = 8",
        "@Eq Nat ({branch}) 7",
        "(let p : Nat := ({branch}); p = 8)",
    ]
    for arg, case, body in product(subjects, branches, bodies):
        result = case.format(subject=arg, value=body)
        for parent in contexts:
            yield parent.format(branch=result)


def local_types() -> Iterator[str]:
    values = ["k", "k : _", "id k", "k+1", "id (k : Nat)", "(k : Nat)", "k.succ"]
    types = ["", " : _", " : (_)", " : Nat", " : (Nat)"]
    results = ["x", "7", "x + 1", "id x", "(x:Nat)", "(x : _)"]
    for arg, typ, body in product(values, types, results):
        yield f"(let x{typ} := ({arg}); {body}) = 7"
        yield f"(let x{typ} := ({arg}); {body} = 7)"
        yield f"(have x{typ} := ({arg}); {body}) = 7"


def annotations() -> Iterator[str]:
    operands = [
        "(x : _)",
        "((x : (_)))",
        "(x:Nat)",
        "(x : _) + 1",
        "id (x : _)",
        "let y : _ := x; id y",
        "let y : Nat := x; y",
        "(x : _) + (x : _)",
        "(let x : _ := 7; x)",
        "(let n : _ := x; n)",
    ]
    comparisons = [
        "{expr} = 8",
        "8 = {expr}",
        "{expr} = (8:Nat)",
        "7 < {expr}",
        "({expr} == 8) = true",
    ]
    uses = [
        "(let f := fun {param} => {test}; f (x := k))",
        "(fun {param} => {test}) k",
        "(let f {param} := {test}; f k)",
    ]
    for param, term, test, form in product(
        ["x", "(x : _)", "(x:Nat)"], operands, comparisons, uses
    ):
        yield form.format(param=param, test=test.format(expr=term))


def constraints() -> Iterator[str]:
    # Infix comparisons and ordinary applications receive type information
    # at different times. Swap the order and give the peer a concrete type.
    inputs = [
        "x",
        "x+1",
        "id (x + 1)",
        "(x:_)",
        "x.succ",
        "x + (1:Nat)",
        "x ^ 1",
        "Nat.succ x",
        "let y:=x; y",
        "let y:=x; y+1",
    ]
    tests = [
        "({expr}) = {other}",
        "({expr}) < {other}",
        "({expr}) != {other}",
        "({expr}) ≤ {other}",
        "{other} ≠ ({expr})",
        "Eq ({expr}) {other}",
        "Eq {other} ({expr})",
        "LT.lt ({expr}) {other}",
        "LE.le {other} ({expr})",
        "Eq (α:=Nat) ({expr}) {other}",
        "@Eq Nat {other} ({expr})",
        "@Eq _ ({expr}) {other}",
        "Nat.lt ({expr}) {other}",
        "Nat.le {other} ({expr})",
    ]
    functions = [
        "(let f := fun x => {test}; f k)",
        "(let f x := {test}; f (x := k))",
        "((fun x => {test}) k)",
    ]
    for body, test, peer, form in product(inputs, tests, ["7", "(7:Nat)"], functions):
        expr = test.format(expr=body, other=peer)
        if "!=" in expr:
            expr = f"({expr}) = true"
        yield form.format(test=expr)


# Use each result both immediately and through a saved function.
_LOCAL_RESULTS = (
    "x",
    "x+1",
    "(x+1 : _)",
    "(x+1 : Nat)",
    "(x+1).succ",
    "x.succ",
    "x.succ + 1",
    "(x).succ",
    "x.add 1",
    "x + 1 + x",
    "2 ^ x",
    "x ^ 2",
    "x ^ (1:Nat)",
    "x <<< 1",
    "x &&& 1",
    "(x+1)^2",
    "(x+1) + (1:Nat)",
    "x + (1:Nat)",
    "x + (id 1)",
    "1 + (id (x+1))",
    "max x 1",
    "min x (1:Nat)",
    "(x+1) - 1",
    "x + Nat.zero",
    "let y := x; y",
    "let y := x + 1; y",
    "let y := x; y+1",
    "let y := x; y.succ",
    "let y := x; 9",
    "let y := x; (y:Nat)",
    "id (x+1)",
    "id x",
    "show _ from x+1",
    "show Nat from x",
    "if True then x else 1",
    "if True then x+1 else 1",
    "if True then x else (1:Nat)",
    "match x with | v => v",
    "match x with | v => v+1",
    "match true with | _ => x",
)
_PROJECTED_RESULTS = (
    "(x, 1).1",
    "(x,1).2",
    "[x].head!",
    "[x][0]!",
    "[x][0]",
    "[x,1][0]!",
    "(some x).getD 1",
    "(some x).getD (1:Nat)",
    "((fun z => z) x)",
    "((fun z => z+1) x)",
    "#[x][0]",
    "#[x][0]!",
    "[x, 1][0]!",
    "[x,x][0]!",
    "[1,x][1]",
    "[x,(1:Nat)][0]!",
    "[x].getLast!",
    "[x,1].head!",
    "[x,(1:Nat)].head!",
    "List.head! [x]",
    "List.getD [x] 0 1",
    "Option.getD (some x) 1",
    "some x |>.getD 1",
    "(x, (1:Nat)).1",
    "(x, (1:Nat)).2",
    "(x, 1).snd",
    "(1, x).snd",
    "(PLift.up x).down",
    "(PProd.mk x 1).fst",
    "PLift.down (PLift.up x)",
    "(1,x).fst",
    "let v := [x]; v[0]!",
    "let v := [x]; v.head!",
    "(0,x+1).2",
    "(x+1,0).1",
    "[x+1].head!",
    "(some (x+1)).getD 1",
    "Nat.succ x",
    "let y:=x;Nat.succ y",
    "let y:=x; y.succ",
    "(fun z => z) x",
    "(fun z => z + 1) x",
    "(fun z => z) (x+1)",
    "let y:=x; (id y).succ",
)


def fields() -> Iterator[str]:
    expressions = _LOCAL_RESULTS + _PROJECTED_RESULTS
    tests = [
        "({expr}) = {other}",
        "{other} = ({expr})",
        "Eq ({expr}) {other}",
        "Eq {other} ({expr})",
        "Nat.lt ({expr}) {other}",
    ]
    for body, test, peer in product(expressions, tests, ["7", "(7:Nat)"]):
        expr = test.format(expr=body, other=peer)
        yield f"(let f := fun x => {expr}; f k)"
        yield f"((fun x => {expr}) k)"


def selections() -> Iterator[str]:
    expressions = [
        "(some {x}).getD {y}",
        "Option.getD (some {x}) {y}",
        "[{x}].headD {y}",
        "List.headD [{x}] {y}",
        "({x},{y}).1",
        "({x},{y}).2",
        "Prod.fst ({x},{y})",
        "Prod.snd ({x},{y})",
        "Prod.fst (Prod.mk {x} {y})",
        "({x},{y}).fst",
        "({x},{y}).snd",
        "(Prod.mk {x} {y}).1",
        "[{x},{y}].getD 0 7",
        "(some {x}).get!",
        "[{x}].head!",
        "[{x},{y}].headD 0",
        "[{x},{y}].getLastD 0",
        "List.getLastD [{x},{y}] 0",
        "let a := some {x}; a.getD {y}",
        "let a := ({x},{y}); a.1",
        "let a := [{x}]; a.headD {y}",
        "let a := {x}; a.add {y}",
        "let a := {x}; (a).add {y}",
        "let a := {x}; a |>.add {y}",
        "let a := {x}; a.succ",
        "let a := {x}; (a).succ",
        "some {x} |>.getD {y}",
        "(some {x}).getD (dflt := {y})",
        "Option.getD (dflt := {y}) (opt := some {x})",
        "List.headD [{x},{y}] 0",
        "List.getLastD [{x}] {y}",
        "[{x},{y}].getD 0 0",
        "[{x},{y}].getLast!",
        "#[{x},{y}].getD 0 7",
        "#[{x},{y}].back!",
        "Array.getD #[{x}] 0 {y}",
        "Array.getD (a := #[{x}]) (i := 0) {y}",
        "List.headD (List.singleton {x}) {y}",
        "List.headD (List.replicate 2 {x}) {y}",
        "List.headD (List.cons {x} []) {y}",
        "({x}::[]).headD {y}",
        "({x}::[{y}]).getLastD 0",
        "let a := [{x},{y}]; a.headD 0",
        "let a := [{x}]; let b := {y}; a.getD 0 b",
        "(let a := some {x}; id a).getD {y}",
        "List.headD (id [{x}]) {y}",
        "List.headD (as := [{x}]) (fallback := {y})",
        "(List.head? [{x}]).getD {y}",
        "[{x}].head?.getD {y}",
        "[{x}].getLast?.getD {y}",
        "[{x},{y}].reverse.headD 0",
        "([{x}] ++ [{y}]).headD 0",
        "({x},{y}).1.succ",
        "(Prod.mk (fst := {x}) (snd := {y})).2",
        "PProd.fst (PProd.mk {x} {y})",
        "PLift.down (PLift.up {x})",
        "(ULift.up {x}).down",
    ]
    elements = ["7", "(7:Nat)", "(id 7)", "(7+1)", "Nat.zero"]
    for x, y, form in product(elements, elements, expressions):
        yield form.format(x=x, y=y)


def blocks() -> Iterator[str]:
    forms = [
        "let p{typ} := {x}; {body}",
        "Id.run do let p{typ} := {x}; return {body}",
        "Id.run do let p{typ} := {x}; let x := {body}; return x",
        "Id.run do let p{typ} := {x}; pure ({body})",
    ]
    bodies = [
        "p",
        "id p",
        "p + 1",
        "(p : Nat)",
        "(p : _)",
        "7",
        "(p : Nat) + 1",
        "p.add 1",
        "p.succ",
        "(p).succ",
        "p |>.succ",
        "(fun x => x) p",
    ]
    for x, typ, body, form in product(
        ["7", "(7:Nat)", "(id 7)", "(7+1)", "(show Nat from 7)"],
        ["", ": _", ": Nat"],
        bodies,
        forms,
    ):
        yield form.format(x=x, typ=typ, body=body)


def unpack() -> Iterator[str]:
    first = [
        "7",
        "(7 : Nat)",
        "(id 7)",
        "(show _ from 7)",
        "(show Nat from 7)",
        "(7 + 1)",
        "(match true with | _ => 7)",
        "Nat.zero",
    ]
    for x, y in product(first, ["8", "(8:Nat)"]):
        for head, expr in [
            ("(u,v)", f"({x},{y})"),
            ("⟨u,v⟩", f"({x},{y})"),
            ("(u,v)", f"Prod.mk {x} {y}"),
        ]:
            for body in ["u", "v", "u + 1", "7", "(7:Nat)", "id u"]:
                yield f"let {head} := {expr}; {body}"
                yield f"Id.run do let {head} := {expr}; return {body}"
                yield f"Id.run do let {head} := {expr}; pure ({body})"
                yield f"match {expr} with | {head} => {body}"


def _all() -> Iterator[str]:
    for group in (patterns, local_types, annotations, constraints, fields):
        yield from group()
    for group in (selections, blocks, unpack):
        for expr in group():
            yield f"(if True then ({expr}) else k) = 7"


def cases() -> Iterator[str]:
    yield from dict.fromkeys(_all())
