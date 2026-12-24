# Executable assertions

A program can compile and return the wrong result. Lean's `#guard`
evaluates a Boolean and reports an error if the result is false. It
also accepts conditions that Lean can convert to a Boolean, such as
decidable equality between natural numbers.

Save this small example as `Readings.lean`.

```lean
/-- Return the last sample, if present. -/
def latest (samples : List Nat) : Option Nat :=
  samples.head?

#guard latest [] == none
#guard latest [3, 8] == some 8
```

## Review a change

First, inspect the source without executing it.

```sh
lean-assess Readings.lean
```

The report counts one program unit and two checks. The workbench uses
the same source-only assessment. Neither tests the output.

After reviewing and trusting the code, its imports and its environment,
use the compiler on this example. **Trusted Lean can run arbitrary
code.** See the [security policy](../SECURITY.md).

```sh
lean-assess Readings.lean --trusted-lean --bundle before --fail-on error
```

The second check fails at line 6. The implementation returns the first
reading, 3, while the expected value is 8. The command exits with status 1.
Open `before/report.html` offline or use **Open report** on
`before/report.json` in the workbench. Filter by `COR011` and inspect
the reported location. The expression and the original compiler message
can contain private data, so this finding uses fixed text.

Change `samples.head?` to `samples.getLast?` and repeat the assessment.

```sh
lean-assess Readings.lean --trusted-lean --baseline before/report.json --fail-on error
```

The report shows one resolved error. With a baseline, the severity
gate checks new findings. Use a score threshold as well to enforce
a minimum even when an error is retained.

## What counts

- Each recognized `#guard` contributes to the optional `checks` count
  in the JSON summary and its file. Omission in reports from v1.13
  means zero. Older versions did not record the count.
- Trusted mode records at most one **COR011** per failing check. An
  ill-typed data expression can cause several Lean messages. A failed
  check affects correctness, the overall error cap and the selected gate.
  A file containing only checks has no program units and no numeric score.
- Successful checks add no weight, program lines or declarations.
  A hundred checks on the same function cannot dilute its deductions.
  Comparison uses the check's data tokens after proof projection.
- A count alone never certifies that every assertion ran. A proof error
  may prevent evaluation. A surrounding `#guard_msgs` can intentionally
  consume an error. The trusted scan reports program failures visible to
  Lean after command processing. It omits diagnostics in recognized proofs.
- Source mode recognizes standard command syntax. A macro or a custom
  grammar can change the interpretation. A user-defined command can use
  a word that also names a function. After a check, the scanner treats
  ordinary Lean names as operands. It checks up to 256 header tokens
  for a separate proof declaration at the command indentation. Trusted
  mode uses the command range from Lean's built-in evaluator.
  `#guard_expr`, tactic checks and `#guard_msgs` itself do not count as
  executable assertions.
- Bounds still apply. For projects that use Lake, use `--trusted-lake`
  only in a trusted, prepared project. See the [assessment guide](guide.md)
  for limits and module selection.

## When Lean leaves a check unresolved

Lean 4.38.0-rc2 can skip a Boolean check without an error when a
recursive helper leaves an unresolved value in the expression. For
example, evaluating this expression with `#eval` produces `false`,
but the following command gives no diagnostic.

```lean
#guard let rec opposite (b : Bool) : Bool := !b; opposite true
```

The trusted report marks the evaluation as **unconfirmed**. Open
**Scope** to see the line and column. A notice by itself has no effect
on scores or gates. It represents a limit on what Lean established.
If the report also contains findings, the score panel still shows the
gate failure or highest severity count. The notice appears separately.

In a term, a `do` block or a data-producing `by` block, the bridge
checks the placeholders Lean created for each recursive declaration.
It uses the helper's own type and source position. A function returning
a proof is excluded, including when its body uses pattern matching or
the group contains a second helper that returns data.

Move the helper to its own definition and run the trusted review again.

```lean
/-- Reverse the supplied Boolean. -/
def opposite (b : Bool) : Bool := !b
#guard opposite true
```

Now Lean reports the failed check. The corrected expectation is
`#guard opposite true == false`.

A JSON report with this notice includes `summary.unconfirmed_checks`
and the affected files have `unconfirmed_check_locations`. Each
location is a pair of line and column numbers at the start of the
command. The notice requires compiler evidence in visible program
tokens. It does not establish that all other checks ran. An unresolved
value confined to a proof stays outside the report.

## Proof helpers in a group

Trusted review uses the compiler’s declaration boundaries when they
are available. Editing a helper that supplies a proof should preserve
the identity of a neighboring failed check. Commas inside a pattern
are part of the same equation. A comma after its body can begin a
different local helper. The group may include both kinds of function.

Source review and declarations rejected before elaboration rely on
local syntax. The scanner recognizes explicit proposition results,
common proof terms and simple uses in the same scope. A callback can
reuse the name of a proof, including in a sibling function, a lambda
or a pattern. Its data arguments still count as program code. A named
argument such as `(step := increment)` uses the parameter name of the
callee. Renaming a proof called `step` should leave that call intact.

A local proof in the first branch of an `if` or `match` does not bind
names in the second branch. The placeholder below belongs to the
program because `step` in the `else` branch calls the original callback.

```lean
def keep (n : Nat) (_h : True) : Nat := n

def choose (ready : Bool) (step : Nat → Nat) : Nat :=
  if ready then let rec step : True := trivial; keep 1 step
  else step sorry
```

In a proof, `first | skip; exact sorry | trivial` keeps both tactics
in the first alternative. In a program, `pure (); return (step sorry)`
keeps both statements. The same rules apply inside a callback.

For directly called parameters with ordinary explicit arrows, source
review reads the argument types. In this example, the first `sorry`
stands for a value of type `Nat`. The second supplies a proof of `True`.
The report points to the first placeholder.

```lean
def chooseValue (step : Nat → True → Nat) : Nat :=
  step sorry sorry
```

These positions belong to `step` only when the code calls it directly.
In `consume step sorry`, the last argument belongs to `consume`.
The source check handles simple names, literals, projections and grouped
arguments. Parentheses around a type leave its argument order unchanged.
In `let step := step sorry`, the right side uses the incoming function.
The new local name takes effect after the assignment.

The same distinction applies to ordinary piped calls. In this program,
`confirm` receives a proof. The placeholder in `certify sorry` is part
of that proof. The final `sorry` still stands for a number.

```lean
def readCount (confirm : True → Nat) (certify : Nat → True) : Nat :=
  let count := confirm <| certify sorry
  count + sorry
```

`certify sorry |> confirm` passes the same proof from the left. A local
function with explicit argument types can take proof and value arguments
in either order. Each member of a `let rec` or `where` group can
introduce different callbacks, even with the same name. Group a compound
argument such as `(xs[0]'bound)` so its parts stay together.

A proof argument ends before the next statement in a `do` block.
A proof on the left of `|>` can be the input of a computation. In
`let result := trivial |> lookup sorry`, if `lookup` has type
`Nat → True → Nat`, the missing number still counts. Conversely,
`let valid := certify sorry` supplies a proof when `certify` has type
`Nat → True`. That use of the placeholder stays outside the grade.

Lean puts a trailing `where` group in scope for the whole body. Each
helper is visible to the others, including those written earlier.
In this example the local `step` takes a number. The outer parameter
of the same name would have taken a proof. The missing number counts.

```lean
def localValue (step : True → Nat) : Nat :=
  step sorry
where
  step (n : Nat) : Nat := n + 1
```

The first action can also share a line with `do`. When the next one
lines up with it, the proof at the end of the first action does not
include the following statement. This example needs a return value.

```lean
def operate (check : True → Id Unit) (cert : Nat → True) : Nat :=
  Id.run do check <| cert 1
            return sorry
```

Inside a `do` block, a `let` initializer can contain a pure expression.
For example, the `sorry` below still supplies the second argument of
`step`, even though it starts a new line. The next action is `return`.

```lean
def localGet (step : Nat → True → Nat) : Nat := Id.run do
  let get := fun (n : Nat) => step n
    sorry
  return get 1
```

If a pattern binding can fail, `let some x := value | return 0`
provides a fallback action. A call in that action can take proof
arguments just like any other call in the sequence. For example,
here the first `sorry` supplies evidence. The second leaves the
fallback value of the program unfinished.

```lean
def next (xs : Option Nat) (check : True → IO Unit) : IO Nat := do
  let some x := xs.map fun n => n+1
    | check sorry
      return sorry
  return x
```

The initializer can also end with a name such as `first`. Outside a
tactic block that name has no special meaning for the fallback. An
inner `let` can continue after a semicolon or on the next aligned
line. Once the inner term has its continuation, a later semicolon can
start a new action in the outer `do` block.

A broken line can also continue an expression. For example, the number
`2` below completes the sum. The semicolon separates the sum from
the `if` expression. The call to `step` takes a proof as its second
argument. The only program placeholder here is in `return`.

```lean
/-- Select a count using an external check. -/
def selectCount (step : Nat → True → Nat) (ok : Bool) : Nat := Id.run do
  let n := let v := 1 +
    2; if ok then step v
      sorry else 0
  return n + sorry
```

The parser also distinguishes the bitwise operations `|||` and `&&&`
from the short-circuit Boolean operations `||` and `&&`. Only the latter
two affect the branch count.

A new line can also start with `.some`, `↑` or `~~~`. Here the inner
`let` ends with the cast to `Int`. The semicolon starts a separate
action. The check takes a proof, and the indented `return` still
needs a program value.

```lean
/-- Confirm a signed value before returning it. -/
def selectValue (check : True → IO Unit) (ok : Bool) : IO Int := do
  let n : Int :=
    let x : Nat := 1
    ↑x; if ok then check sorry
                   return sorry
  return n
```

An early `return`, `break` or `continue` can make later actions
unreachable. Lean sometimes skips type-checking the remaining actions
in that sequence. In trusted mode, look for `COR007` on the first action
Lean skipped. Even if `#guard_msgs` consumes that warning, the scanner
can use the jump recorded by Lean, the parser’s sequence boundaries and
explicit callback types to identify proof arguments in skipped actions.
A missing value in unreachable code still counts as unfinished program
code. Remove dead actions or move them before the jump, then reassess
to see the compiler’s diagnosis of code it can reach.

A predicate such as `def Ready (n : Nat) : Prop := n = 0` needs an
argument before it can serve as a proposition. A callback expecting
`Ready 0` takes a proof. If a library also provides a data type named
`Ready`, a bare `Ready` can refer to that type. Source review counts
the required and optional inputs of simple signatures separately.
In `def Fits (n : Nat) (limit : Nat := 5) : Prop := n ≤ limit`,
`Fits 2` is a proposition. Only `limit` has a default. Lean also
accepts `(limit := 5)` and `(limit : optParam Nat 5)`. The scanner
counts all positions through the last required argument of an
ordinary positional call. It follows simple aliases. For example,
`abbrev Items := List` still takes a type. The alias
`abbrev Counts := List Nat` already specifies that type.
Grouping the result in `Nat → (Nat → Prop)` leaves two inputs,
just as in `Nat → Nat → Prop`. When
two visible names accept the same number of arguments, the types of
the arguments can determine which one Lean uses. A relation such as
`Trans` can take a predicate function directly. For ambiguous names,
inspect the reported ranges and use trusted review.

Parameter names in a declaration are part of the caller interface.
Lean can accept a named argument such as `(valid := by decide)`.
Changing a public parameter name can break such a call. A finding on
the signature may therefore display that name. A finding on the body
omits the proof term at a recognized proof argument position.

Use trusted review for dependent functions, implicit or reordered
arguments, custom notation and indirect calls.

The scanner looks up to 96 tokens into a local header and limits
repeated inspection of nested terms. Custom syntax, complex shadowing
or incomplete code can leave a boundary uncertain. Check the excluded
ranges and avoid sharing raw reports containing sensitive names or
compiler output.

## Source text and locations

The scanner strips one leading UTF-8 byte order mark and reads CRLF
as one newline. It passes the normalized text to Lean. A separate
build of the original file may reject the byte order mark before
an import. Use plain UTF-8 without a mark for files shared with Lake.
Locations count Unicode code points starting at column one.
