# Does this notation describe a proof or a value?

Look at the type of the whole declaration. A comparison can be an
input to a data type. The value that carries it is still program code.

```lean
/-- Check whether a payload fits the available capacity. -/
abbrev Fits (used limit : Nat) : Prop := used ≤ limit
/-- A payload paired with evidence that it meets the condition. -/
def Ticket (α : Type) (p : Prop) : Type := Subtype fun _ : α => p
local notation:45 n:46 " fits " limit:46 => Fits n limit
local notation:30 payload:31 " audited " p:31 => Ticket payload p

example : 12 fits 16 := by sorry
/-- Record the accepted twelve-byte payload label. -/
def stored : String audited 12 fits 16 := by sorry
```

The first body supplies evidence of `Fits 12 16`. It is excluded from
all six scores. The second body has to build a `Ticket String (Fits 12 16)`.
It must supply a string. The missing value receives **COR001** even
though both bodies use identical tactics.

Paste the example into **New assessment** in `lean-assess serve`.
Open **Scope** to check the proof range and choose **Revise code**.
Replace the last `by sorry` with `⟨"sent", by decide⟩` and choose
**Compare revision**. The program error should resolve. Editing only
the first example should leave scores and findings unchanged.

## How the scanner groups the terms

The notation for `fits` has precedence 45. The right input of `audited`
accepts precedence 31 or higher, so it includes `12 fits 16`. The
outer expression constructs a data type. Changing operand priorities
can change that grouping. Parentheses make the intention explicit.

Source mode uses visible notation declarations in the same file. It
checks simple direct expansions, including fixed arguments, aliases
such as `abbrev Rule := Nat → Prop`, and unambiguous uses of a symbol
in different sections. It recognizes prefix, postfix and infix forms
and simple forms with several literal delimiters. It never runs a user
parser. It ignores the interiors of grouped operands while looking for
the outer operator.

An ordinary product or sum contains data. Lean also has a polymorphic
product, `PProd`, written `×'`. Both `True ×' True` and `2 = 2 ×' 3 = 3`
require proofs. A value of type `Nat ×' True` still supplies a number.
A sum such as `True ⊕' True` still makes a choice between alternatives.
The scanner keeps the program in both of those last two cases.

A pair in the domain of an existential stays inside that proof. For
example, `∃ p : Nat × Nat, p.1 = p.2` asks for evidence.
`(x : Nat) ×' (y : Nat) ×' x > y` must supply the two numbers. The
scanner also counts explicit section parameters that a predicate
acquires from the types of its fields or constructors.

Both `exists` and `∃` introduce local binders. A visible notation such
as `∃ₜ Nat, Bool` can instead name a data type. The scanner checks the
declared form first. A bare typed binder like `p : Nat × Nat` cannot
fill a simple term slot before the comma. The spelling matters too.
Declaring a single symbol `∃n` leaves `∃ n, n = 2` as a proof.
An infix `∃` or a leading form that requires a missing keyword
also leaves the ordinary binder intact. The scanner indexes typed
binders once per expression.
When two custom expressions are compared, the outer equality can
still make the entire declaration a proof.

For a single explicit lambda parameter, the type of the result
matters. Applied to `(1 fitsIn 4)`, the function `(fun b : Prop => b)`
returns a proposition. The function `(fun b : Prop => Decidable b)`
returns a type whose value is a decision. The scanner also accepts a
complete tightly binding notation such as `fitsIn[1, 4]` in that slot.

The scanner limits a search to eight candidate forms and a chain to 64
operators. If too many forms share a marker like `∃`, even an ordinary
existential with that marker can stay in review. Recursive type
recognition stops past depth 16. For example,
a more deeply nested product of propositions can remain in review.
The scanner keeps ambiguous terms in review. It checks at most 256
field or constructor labels when inferring section inputs. Imported
notation, custom precedence expressions, complex macros and
type-directed overload resolution can still produce a wrong
classification. Check **Scope**. For code and
dependencies you trust, compare the result with `--trusted-lean` or
`--trusted-lake`. These modes can execute project code.

### Where the colon belongs

In `xs <+: ys`, `xs <:+ ys` and `xs <:+: ys`, the operator tests whether
`xs` is a prefix, a suffix or a contiguous part of `ys`. The colons
belong to the operator. The scanner also recognizes colons inside
contiguous symbols introduced by visible local notation.

```lean
def contains (xs : List Nat) : Bool :=
  decide ((sorry : List Nat) <:+: xs ∨ xs = [])

def count (xs : List Nat) : Nat :=
  let _evidence := (sorry : [1] <:+: xs)
  xs.length
```

`contains` is missing an input to its comparison. The assessment reports
`COR001` at the first `sorry`. The second `sorry` has a proposition as its
type and is excluded. Neither list operator needs spaces inside its spelling.

## Check the classifier

With Lean 4.38.0-rc2 on the path, run these commands at the repository root.

```sh
python3 -m unittest tests.test_coursework tests.test_judgments tests.test_operator_roles
python3 -m tools.notation_study
```

The [paired exercises](../tests/notation_cases.py) keep data holes next
to proofs. The [packet](../tests/fixtures/local-notation/Packets.lean)
and [quota](../tests/fixtures/local-notation/Quota.lean) files were
labelled independently. The [generated study](../tools/notation_study.py)
asks Lean to print the type of each expression. It drops every expression
that produced an error, including those for which Lean printed the type
of only an initial fragment. It compiles the accepted examples again
and checks the program locations and proof ranges individually.
