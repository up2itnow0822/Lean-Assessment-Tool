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
  or an ascription such as `([4, 5] : List Nat).head sorry`.
* Some method signatures come from the pinned Lean `Init` library.
  [The extractor](../tools/InputOracle.lean) records input roles and
  selected projection result types. [Verification](../tools/verify.sh)
  regenerates the table and compares the bytes. Source review reads
  the packaged table without loading a compiler or a project.

This analysis needs a visible signature and a supported call form.
Overloaded notation, generated declarations, partial applications,
instance search, generalization, higher-order helpers and complex
receiver types can leave inputs unresolved. An unknown argument may
still contribute to a finding. An ambiguous nested `by` block may be
excluded. Check the ranges before acting on a grade.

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
Recovery after an error and custom elaborators can limit these records.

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
