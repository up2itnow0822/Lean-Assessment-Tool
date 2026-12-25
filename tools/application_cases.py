"""Compiler comparison cases for named, conditional and locally supplied arguments."""

from collections.abc import Iterator

HELPERS = """set_option linter.unusedVariables false
def relay {α : Sort u} (item : α) : α := item
def relayAlias := @relay
def again := @relayAlias
def identityAlias := @id
def direct {α : Sort u} : α → α := fun x => x
def arrow : {α : Sort u} → α → α := fun x => x
def labelledAmount : {α : Sort u} → (balance : α) → α := fun x => x
def checked : ∀ {α : Sort u}, α → α := fun x => x
def paired {α : Sort u} (left : α) : (right : α) → Prop := fun y => left = y
def pairAlias := @paired
"""
FORMS = (
    "id (a := tally) = tally",
    "id (a := tally) (α := _) = tally",
    "_root_.id (a := (tally)) = tally",
    "(id (a := tally)) = tally",
    "identityAlias (a := tally) = tally",
    "direct tally = tally",
    "arrow tally = tally",
    "labelledAmount (balance := tally) = tally",
    "checked tally = tally",
    "relay (item := tally) = tally",
    "relayAlias (item := tally) = tally",
    "again (item := tally) = tally",
    "paired (right := tally) (left := tally)",
    "pairAlias (left := tally) (right := tally)",
)
FIXED = (
    "id (a := tally) (α := Nat) = tally",
    "id (α := Nat) (a := tally) = tally",
    "identityAlias (a := tally) (α := Nat) = tally",
    "@direct Nat tally = tally",
    "arrow (α := Nat) tally = tally",
    "labelledAmount (balance := tally) (α := Nat) = tally",
    "checked (α := Nat) tally = tally",
    "again (item := tally) (α := Nat) = tally",
    "pairAlias (α := Nat) (right := tally) (left := tally)",
)


def conditions() -> Iterator[str]:
    """Vary the arm supplying k, grouping, annotations and the type of the other arm."""
    branches = [
        "k",
        "7",
        "(7:Nat)",
        "id k",
        "id 7",
        "Nat.succ k",
        "Nat.succ 7",
        "(k:Nat)",
        "(if True then 0 else 1)",
        "(if True then k else 1)",
        "k + 1",
    ]
    for left in branches:
        for right in branches:
            bare = f"if True then {left} else {right}"
            yield from [
                f"({bare}) = 7",
                f"7 = ({bare})",
                f"Nat.succ ({bare}) = 8",
                f"@Eq Nat ({bare}) 7",
            ]
    for i in ["k", "0", "(0:Nat)", "id k"]:
        for j in ["k", "7", "(7:Nat)", "id k"]:
            for v in ["k", "8", "(8:Nat)", "id k"]:
                yield f"(if False then {i} else if False then {j} else {v}) = 7"
                yield f"(if False then {i} else (if False then {j} else {v})) = 7"
                yield f"(if True then if False then {i} else {j} else {v}) = 7"
                yield f"(if True then (if False then {i} else {j}) else {v}) = 7"
    for cond in [
        "k = 7",
        "@Eq Nat k k",
        "k > 4",
        "id k = 7",
        "if False then k = 7 else False",
        "decide (k = 7)",
        "k == 7",
        "let t := k; t == 7",
        "h : k = 7",
        "h : @Eq Nat k k",
    ]:
        for left, right in [("1", "2"), ("k", "2"), ("2", "k"), ("id k", "k"), ("(0:Nat)", "k")]:
            yield f"(if {cond} then {left} else {right}) = 7"


def applications() -> Iterator[str]:
    """Use labels and explicit type arguments in both call and parameter order."""
    for form in FORMS + FIXED:
        yield form.replace("tally", "k")
    for term in ["k", "(id k)", "(k:Nat)", "(k + 4)", "(Nat.succ k)", "(if True then k else 8)"]:
        for fun, label in [
            ("id", "a"),
            ("identityAlias", "a"),
            ("again", "item"),
            ("relay", "item"),
            ("labelledAmount", "balance"),
            ("relayAlias", "item"),
        ]:
            for argument in [
                "V",
                "(L := V)",
                "(α := Nat) (L := V)",
                "(L := V) (α := Nat)",
                "(α := _) (L := V)",
                "(L := V) (α := _)",
            ]:
                value = fun + " " + argument.replace("V", term).replace("L", label)
                yield from (
                    f"{value} = 7",
                    f"7 = {value}",
                    f"Nat.succ ({value}) = 7",
                    f"({value} : Nat) = 7",
                    f"Eq 7 ({value})",
                )
        for pattern in [
            "Prod.mk (fst := V) (snd := 0) = (7,0)",
            "Prod.mk (snd := V) (fst := 0) = (0,7)",
            "Prod.mk (fst := V) (snd := V) = (7,7)",
            "Prod.mk (α := Nat) (fst := V) (snd := 0) = (7,0)",
            "Prod.mk (β := Nat) (fst := V) (snd := 0) = (7,0)",
            "Prod.mk (snd := V) 0 = (0,7)",
            "Prod.mk (snd := V) (β := Nat) 0 = (0,7)",
            "List.cons (tail := []) (head := V) = [7]",
            "List.replicate (a := V) (n := 1) = [7]",
            "List.replicate (a := 1) (n := V) = [1]",
            "some (val := V) = some 7",
            "Option.some (val := V) = some 7",
            "Sum.inl (val := V) (β := Nat) = Sum.inl 7",
            "Sum.inr (val := V) (α := Nat) = Sum.inr 7",
            'Function.const String (a := V) "" = 7',
            "HEq V 7",
            "@HEq Nat 7 _ V",
            "@HEq _ V Nat 7",
            "Ne (b := V) (a := 0)",
            "Ne (b := V) (a := (0 : Nat))",
            "GT.gt (b := V) (a := 9)",
            "GT.gt (b := V) (a := (9:Nat))",
            "(bne (b := V) (a := 7)) = false",
        ]:
            yield pattern.replace("V", term)
    yield from paired_inputs()


def paired_inputs() -> Iterator[str]:
    """Swap the left and right labels while leaving one type open or making it concrete."""
    for fun in ["paired", "pairAlias"]:
        for a in ["k", "7", "(7:Nat)", "id k", "(k : Nat)", "(Nat.succ k)"]:
            for b in ["k", "7", "(7:Nat)", "id k", "(k : Nat)", "(Nat.succ k)"]:
                for args in [
                    f"(left := {a}) (right := {b})",
                    f"(right := {b}) (left := {a})",
                    f"(right := {b}) ({a})",
                    f"(α := Nat) (right := {b}) (left := {a})",
                ]:
                    yield fun + " " + args


def closures() -> Iterator[str]:
    """Compare direct lambdas with local functions, aliases and chained aliases."""
    unary = (
        "relay",
        "relayAlias",
        "again",
        "identityAlias",
        "direct",
        "arrow",
        "labelledAmount",
        "checked",
        "id",
    )
    operators = [
        "paired z 7",
        "paired 7 z",
        "paired z z",
        "paired (left := z) (right := z)",
        "pairAlias z 7",
        "paired z (7:Nat)",
        "paired (7:Nat) z",
        "@paired Nat z 7",
        "yes z 7",
        "yes 7 z",
        "yes z z",
        "echo z 7",
        "echo z z",
        "yes (id z) 7",
        "send z 7",
        "asks 7 z",
        "asks z 7",
        "@Eq Nat z 7",
        "Eq z 7",
        "id z = 7",
        "@id Nat z = 7",
        "z = 7",
        "z = z",
        "(z:Nat) = 7",
        "Nat.succ z = 8",
        "z + 1 = 8",
        "5 = z",
        "z = (7:Nat)",
        "z = id 7",
    ]
    for f in unary:
        operators += [f"{f} z = 7", f"{f} z = z", f"@{f} Nat z = 7", f"{f} (id z) = 7"]
    for op in operators:
        for arg in ["k", "(k:Nat)", "(id k)", "(Nat.succ k)", "(k+1)"]:
            yield f"(fun z => {op}) {arg}"
            yield f"(let runNow := fun z => {op}; runNow {arg})"
    yield from aliases(unary)


def aliases(unary: tuple[str, ...]) -> Iterator[str]:
    """Let a projected helper carry a result type through one or two local names."""
    for fun in ["paired", "yes", "pairAlias", "Eq", "echo"]:
        for arg in ["k", "(k:Nat)", "(id k)", "(Nat.succ k)"]:
            for sel in [f"{arg} 7", f"7 {arg}", f"{arg} {arg}", f"{arg} (7:Nat)", f"(7:Nat) {arg}"]:
                yield f"(let target := {fun}; target {sel})"
                yield f"(let target := {fun}; let forward := target; forward {sel})"
                yield f"(let target := @{fun}; target {sel})"
    for f in unary:
        for arg in ["k", "(k:Nat)", "(id k)", "(Nat.succ k)"]:
            for h in [
                f"(let x := {f}; x {arg})",
                f"((fun z => {f} z) {arg})",
                f"(let x := fun z => {f} z; x {arg})",
                f"(let x := {f}; let y := fun z => x z; y {arg})",
                f"(let x := @{f}; x {arg})",
            ]:
                yield f"{h} = 7"
                yield f"Nat.succ {h} = 8"
                yield f"7 = {h}"
    yield from [
        "(let x := id; x k = 7)",
        "(let x := fun z => z = 7; x k)",
        "(let x := fun z => z = z; x k)",
        "(let x := yes; x k 7)",
        "(let x := fun z => yes z z; x k)",
        "(let x := fun a => a = 7; let y := x; y k)",
    ]


def cases() -> Iterator[str]:
    yield from applications()
    yield from conditions()
    yield from closures()
