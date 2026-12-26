# Function inputs and deferred values

Consider a function that reserves a bin. The first input chooses
the bin. The second justifies the choice.

```lean
/-- Return a permitted bin number. -/
def reserve (n : Nat) (_allowed : n < 10) : Nat := n

/-- Choose a bin for the next delivery. -/
def delivery : Nat := reserve sorry sorry
```

Save those lines as `Bins.lean`. From the same directory, run
`lean-assess Bins.lean --fail-on error`. Expect **one COR001** at
the first `sorry`, line 5, column 31. The second argument is a proof.
Use **Scope** in an HTML report to see the excluded range.

Change the last line to `def delivery : Nat := reserve 4 sorry`.
The error clears. Lean will still warn about the incomplete proof.
The result says nothing about the validity of that proof. To finish
the example, use `reserve 4 (by decide)` and check it with Lean.

## How the scanner decides

Source review reads types visible in the files you selected. If the
definition of `reserve` moves into an imported file, include both files
and run at the module root. With the signature available, the following
two calls use the same numeric input and the same proof.

```lean
def forward : Nat := reserve 4 sorry
def named : Nat := reserve (_allowed := sorry) (n := 4)
```

* The scanner puts named arguments into their declared slots, then
  assigns the remaining positional arguments. Grouping can start another
  application. A local variable can shadow a function with the same name.
* In `xs.head sorry`, a known list receiver supplies the list input of
  `List.head`. The remaining argument proves the list is nonempty. In
  `xs.head!`, the partial operation itself merits review.
  The receiver type can come from a parameter, a typed local binding
  or an ascription such as `([4, 5] : List Nat).head sorry`. A value
  declared with an explicit type, such as `def ids : Std.TreeSet Nat := ∅`,
  can also supply the receiver.
* The expected type of a returned function can identify its parameter.
  In `def widen : Fin 9 → Fin 10 := fun i ↦ i.castLE sorry`, the
  scanner reads `i` as a `Fin 9`. The argument to `castLE` proves
  a bound. A method with the same name on a different type can take a
  program value. The scanner can also follow a fully supplied recursive
  `@f` call in a definition with all inputs after the colon, including
  a direct `Option.casesOn` on its result.
* A callback can be returned from either side of a branch. Equation
  patterns consume inputs before the remaining function is applied.
  A simple `let g := f` can carry the signature of a known callback
  into its local scope. A later binding of `g` can change that signature.
  When `f : True → Nat`, the call `id f True.intro` applies the
  returned function to a proof. A local `id` may return a different
  function. The scanner checks for that shadowing.
* If `cash (_paid : True) (amount : Nat)` and `credit (_ok : True)
  (price : Nat)` both return a number, `let f := if flag then cash else credit`
  preserves the order of the inputs. In `f sorry sorry` the second term
  needs a number. Lean uses the first branch's parameter names for named
  calls. The scanner follows a short selection through a pair as well.
  It stops following different pairs after 32 levels or 4,096 distinct
  group comparisons. It also recognizes simple sections such as
  `(cash · ·)`, where the two dots denote separate arguments.
* A value can be missing inside a type. In `def seat (i : Fin (n :=
  Nat.add 1 sorry)) := i.val + sorry`, the first placeholder sets a
  numeric bound. A report taken before the first placeholder appeared
  can distinguish the new issue from the one in the body. The same
  distinction applies when a typed callback computes the bound. For
  `f : True → Nat` the input of `f sorry` is evidence. For `f : Nat → Nat`
  it is a missing value. Inspect the input types when reviewing a repair.
* A condition can select the function before its arguments arrive.
  Suppose `cap` and `extra` both take a proof followed by a number.
  In `Fin ((if b then cap else extra) sorry sorry)`, only the second
  `sorry` makes the bound incomplete. The same rule applies if you
  first save the selected function in a local variable.
* For `xs : List Nat`, both `xs.getD 0 sorry` and
  `xs.foldl (fun a b => a + b) sorry` need a number. In the first call
  the missing value is the fallback. In the second it starts the sum.
  The list fills different input positions in the two functions.
  The step in `xs.foldl (fun a n => a + n + sorry) 0` also needs
  a number. A missing operand inside the step changes the result.
* A lookup can return a function. Suppose `air` and `road` both
  have type `True → Nat → Nat`. In `[air].headD road sorry sorry`,
  `road` is the fallback. The function selected by `headD` takes
  the last two arguments. The first is a proof and the second is
  an unfinished number. In `[air].head (by decide) sorry sorry`,
  `by decide` separately proves the list is nonempty. The same
  number is still missing.
* The element type can also be written as a local type annotation
  or a named function type, as in `abbrev Price := True → Nat → Nat`.
  For `rates : List Price`, the `rate` in
  `rates.map (fun rate => rate sorry sorry)` takes a proof, then a
  distance. [Try a complete example](programs.md#why-does-the-report-flag-just-one-missing-input).
  A selected function can keep its own parameter names even if its
  fallback calls the same inputs by different names. Read those labels
  on the collection element when you use named arguments.
* A lookup can take its fallback later. Given the definition
  `def fetch (xs : List City) := xs.headD`, the expression
  `fetch rates` still needs a fallback. In
  `(fetch rates localRate).quote True.intro 6` the fallback is
  `localRate`, the proof is `True.intro`, and the distance is `6`.
  [Compare the two routes](guide.md#why-do-the-two-missing-distances-appear-in-different-columns)
  to see how the element type determines the method and its argument order.
* In the routes example, `let f := (rates.map (·.change)).headD; f localRate`
  can use `localRate` while inferring the result. If you instead write
  `def f := (rates.map (·.change)).headD` at file scope, the definition
  fixes the element type to `Coast` before anyone calls `f`. The method
  now takes the distance first. A file-level declaration also fixes the
  type of a copied value, even when it is a number.
* [Price a lot from a saved lookup](guide.md#why-do-three-loose-pieces-and-three-boxes-cost-different-amounts)
  to follow this process through an array. The first application
  supplies the index. The next one supplies the record, including
  its proof and the program value that determines the price.
* A grouped receiver does not always have the same type as the input
  to its left. In `convert xs |>.width`, look up `width` on the
  result of `convert`. A nested `let` or pattern can give `xs` a
  different type before a call. Check the receiver at the call site
  when reviewing a link. The source reader follows simple written
  types and bounded applications. It cannot reconstruct arbitrary
  typeclass choices or the behavior of custom elaborators.
* The `motive` of a recursor tells Lean what each branch returns.
  In `Nat.rec (motive := fun _ => Nat) sorry (fun _ n => n + 1) 3`
  the base case needs a number. With `True` as the motive's result,
  the base case needs evidence. The source reader uses the
  [recorded order of the arguments](../tools/RecursorOracle.lean).
  If the motive is `fun _ => True → Nat → Nat`, the result is
  itself a function. Arguments after the recursor belong to that
  function, including when the call continues outside parentheses.
* Each arm of `dite` takes a hypothesis before it can return a
  function. For an arm written as `fun _ f g ↦ f n + g h`, the
  first input of the result describes `f`. It still describes `f`
  when the arm is written as `fun _ ↦ fun f ↦ fun g ↦ f n + g h`.
* An explicit type can distinguish identical pairs inside a call.
  In `(⟨3, h⟩ : Fin 8)`, the second field is evidence. In
  `(⟨3, n⟩ : Nat × Nat)`, it is a number. The distinction
  applies even when both calls return a bounded value.
* Some method signatures come from the pinned Lean `Init` and `Std` libraries.
  [The extractor](../tools/InputOracle.lean) records input roles and
  selected projection result types. For example, the third explicit
  argument to `Std.HashMap.get stock key h` proves membership. With
  `import Std.Data.HashMap.Basic`, changing `h` does not change the
  grade. The key is still assessed, including when written `stock.get key h`.
  Source review follows recorded public import links and uses visible
  project definitions first. It does not assume every module imports `Std`.
  [Verification](../tools/verify.sh)
  regenerates the table and compares the bytes. Source review reads
  the packaged table without loading a compiler or a project.
* After `let ys := xs.set 0 v` on an array, `ys` is the updated array.
  Lean supplies a default proof for the bound. In `ys.set i w h`,
  review `i` and `w`. Leave `h` out of the score. Giving the element
  type with `(α := Nat)` does not fill the index. By contrast, after
  `let put := @Array.set Nat xs 0 v`, `put` still expects the bound.
* A method can take a proof as its receiver and return a number.
  For `def True.ship (_ok : True) (fee : Nat) := fee + 1`, the
  program `(True.intro).ship 8` uses `True.ship` and pays 9.
  Replacing the receiver with another proof of `True` should leave
  that link in place. Replacing the fee with `sorry` needs attention.
* The written type `(fee : optParam Nat 7)` includes the same default
  as `(fee : Nat := 7)`. A missing number in either spelling warrants a
  finding. A default for a parameter of type `True` supplies evidence.
* A default value can depend on earlier parameters. For example, in
  `(n : Nat := stock.get key h)`, the scanner uses the type already
  given for `stock`. If it is a recognized hash map, assessment includes
  the key and excludes the membership proof. Reading
  `(n : Nat := xs.head!)` with `xs : List Nat` warrants a review of the
  empty-list case. You can still pass an explicit value for `n`.
  A later parameter with the same name cannot change an earlier default.
  The same rule applies to a callback like `get : Nat → True → Nat`.
* Lean can store a tactic default to run at the call site. For an
  untyped `(h := by …)`, the offline scanner records uncertainty and
  leaves the tactic out of scoring. Trusted review can use the compiler's
  inferred parameter type. For example, `Nat.succ n` can constrain
  `n` to be data even when its type is omitted. Add a type annotation to
  make that distinction available to offline readers. If the default
  is stored as syntax, the scanner still uses visible function signatures
  to separate the arguments inside it. For example, in
  `by exact stock.get 3 h`, it checks the number and excludes `h`.
  Lean may supply evidence for the stored value at the calling expression.
* `@` exposes inputs that Lean normally infers. Parentheses matter.
  In `(@choose Nat) x h`, `@` applies to the inner call. The scanner
  accounts for supported section variables, including changes scoped
  to one command with `variable (α) in`. A nearby class instance need
  not be an input. For example, using `xs.length` on a list does
  not require `Inhabited α`, but `xs.headD default` does.
* A name used in the body can add an argument to the function, even
  when used only in a local proof. A field label or a name introduced
  by a local pattern has a different scope. On trusted code, use Lean's
  `#check @functionName` to inspect the full order. See the
  [delivery example](input-development.md#independent-review-of-e4f7e47).
  An identifier introduced by a quantifier belongs to its type.
  A named hole and its matching `case` label refer to a goal.
  [Renaming these](input-development.md#independent-review-of-4af48b1)
  should leave the assessment unchanged.
* In `0#8` the width is a program input. In `0#'(by decide)` the
  parenthesized argument proves that the value fits. A chain such
  as `row.1.items` supplies one value. The next proof argument
  begins after the chain.

This analysis needs a visible signature and a supported call form.
Overloaded notation, generated declarations, partial applications,
instance search, generalization, higher-order helpers and complex
receiver types can leave inputs unresolved. An unknown argument may
still contribute to a finding. An ambiguous nested `by` block may be
excluded. Check the ranges before acting on a grade.

### Why can the same lookup produce a different bill?

A shipping program stores three boxes, with twelve pieces per box.
Someone changes how it looks up a quantity. The number stays the same
but the bill falls from 252 to 21. Use **Programs** to see which
`price` method each calculation calls.

Save this as `Units.lean`.

```lean
abbrev Pieces := Nat
abbrev Boxes := Nat
def Pieces.price (n : Pieces) (_ok : True) (unit : Nat) := n * unit
def Boxes.price (n : Boxes) (unit : Nat) (_ok : True) := 12 * n * unit
def spare : Pieces := 3
def stock : List Boxes := [3]

def indexed := stock[0]?.getD spare
def firstBox := stock.head?.getD spare
def byIndex := indexed.price True.intro 7
def byHead := firstBox.price 7 True.intro
#guard byIndex == 21
#guard byHead == 252
```

Run `lean-assess scan Units.lean --fail-on error --bundle units`.
In `units/report.html`, open **Programs** and find `byIndex`.
Follow **Uses** to `Pieces.price`. Compare `byHead`, which uses
`Boxes.price`. In the first lookup, Lean can still infer the element
type from `spare`. In the second, `stock.head?` already has type
`Option Boxes`. Both lookups find an entry. Even so, the fallback
type can affect the bill.

Try replacing **both** `True.intro` and `7` in each call with
`(by exact sorry)`. Scan with `--bundle draft`. The two missing
prices should appear on lines 10 and 11, in opposite argument
positions. Restore the two sevens. Scan with
`--baseline draft/report.json --bundle repaired` to check that
both errors clear even with unfinished proofs. If you also try the
draft in trusted mode, expect two additional **COR011** findings
because Lean cannot evaluate either check with a missing price.
Those clear when the prices return.

After restoring the proofs, run `lean Units.lean` on this trusted
example. Change the first expected price to 252. The command
`lean-assess scan Units.lean --trusted-lean --fail-on error` now
reports **COR011** at line 12. Source review counts the checks and
leaves their execution to Lean. In a shipping system, use distinct
structures for different units so the type checker can reject a mix-up.

### How often does source review identify the proof inputs?

For one bounded experiment, the
[compiler inventory](../tools/SlotOracle.lean) reads the input types of
compiled library definitions. The [comparison](../tools/input_coverage.py)
selects 23,948 written `def` and `abbrev` declarations across 1,744
files by their names and source positions. It appends calls to each
file **in memory**, supplying identical `sorry` tokens for data and
proofs. Each file is scanned on its own. This tests which positions
remain visible. The artificial calls are never run or typechecked.

| Call form | Data positions kept | Proof positions excluded |
| --- | ---: | ---: |
| Ordinary | 46,209 / 46,209 | 851 / 868 |
| All arguments supplied with `@` | 65,519 / 65,519 | 1,513 / 1,662 |
| Only the first argument inside `(@f …)` | 53,545 / 53,545 | 841 / 868 |
| All arguments with `@`, using `Nat` for a leading type parameter | 59,780 / 59,780 | 1,513 / 1,662 |

For example, 90 definitions had at least one visible proof input in
the fully explicit experiment. These are potential false findings.
The figures apply to this sample and cannot establish accuracy on
other projects. Inspect the `gaps` array to find affected names.
To repeat with a trusted Lean 4.38.0-rc2 source checkout and the
matching installed compiler, run this from the assessor repository.

```sh
python3 -m tools.input_coverage --trusted-reference /path/to/lean4-4.38.0-rc2
```

## Later assignments

Lean can leave parts of a program for tactics to supply later.

```lean
structure Reading where
  checked : True
  value : Nat

def sample : Reading := ⟨?valid, ?number⟩
where finally
  case number => exact sorry
  case valid => exact sorry
```

The error belongs to `case number`. It supplies the data field even
though that field comes second. Replacing just that `sorry` with `42`
clears the error. The `valid` branch supplies evidence.

Supported `by refine` and `where finally` forms use the same distinction.
Named cases select a goal by its name. Bullets use the remaining order.
An action shared by several goals can supply a program value and stays
visible. For example, `case valid | number => exact sorry` affects
both fields above and reports a single missing value. A `finally`
clause in a `try` block is cleanup code. Missing
values in that code remain actionable even when nearby proofs are hidden.

Some delayed goals depend on the types of intermediate expressions or
on tactics that introduce, solve or reorder other goals. Source review
can leave those clauses visible. On **trusted input only**, run
`lean-assess --trusted-lean Bins.lean` with Lean 4.38.0-rc2. Lean can
execute arbitrary code during compilation. The compiler review uses
the goal types and assignments available in Lean's elaboration records.
For example, in `Fin (by cases true <;> exact sorry)` the source
reader can identify the expected number, but Lean knows which goals
the tactic actually solved. A finding that depends on this information
has compiler evidence. A tactic inside an excluded proof remains outside
the assessment. Recovery after an error and custom elaborators can
limit these records.

## Scores at a threshold

One medium-confidence warning costs 9.6 points. With 96 program
units the divisor is 19.2. The exact deduction is 0.5. Ties to even
rounds this to zero, so a 100-point minimum can still pass. An
independent `--fail-on warning` gate can still fail. Use the
[scoring guide](guide.md#understand-the-scores) to interpret a report.

Starting in 1.14 the assessor keeps the deduction and weighted average
exact until each rounding step. The offline report reader checks older
v1 results with their original arithmetic. Create a fresh baseline when
upgrading if changed proof boundaries or rounding affect your project.
