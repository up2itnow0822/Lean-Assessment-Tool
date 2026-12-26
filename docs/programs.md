# Find a declaration and trace its uses

Use **Programs** to inspect a declaration even when it has no findings.
Try [a complete review](workshop.md) or open an assessment you already have.

| Task | Control |
| --- | --- |
| Find a name or path | Search in **Programs**. Results include the filename and line. The search ignores case. |
| Review one file | Select it under **Files**, then choose **Browse all programs**. **Clear file filter** restores all files while keeping any typed query. |
| Review the public surface | Select **Public**. **Internal** shows named entries the report does not classify as public. **Unnamed** includes program examples and commands. |
| Skip ahead | With at least three result pages, enter a page number and press Enter or **Go**. Use the arrows for adjacent pages. |
| Read the code | In a live working copy, **Edit at line** opens that file at the start of the declaration. Saved reports contain metadata and excerpts only. |

### Follow a dependency

Select a row. The detail shows the kind, visibility, path, source line,
program length, parameter and decision counts, and whether a docstring
was recorded. A decision count describes recognized branching syntax.
It does not count runtime paths or predict test coverage.

- **Uses** lists direct same-file references recorded for this declaration.
  A reference in the signature can point to a type.
- **Referenced by** goes the other way. An empty list is insufficient
  evidence to remove a definition. Other files, notation, re-exports,
  implicit arguments and generated code can use it.
- **Back to previous program** restores the previous page, filters and
  keyboard focus on the link you followed. **Return to program list** moves
  focus to the selected row. Changing the selection directly begins a new trail.

Following a link scopes the list to that file and clears filters that might
hide the target. If several declarations use exactly the same spelling,
**Uses** shows the spelling and a warning without choosing a destination.
If equivalent spellings compete, such as `tune` and `«tune»`, a new assessment
omits the ambiguous name. Earlier reports can retain it with a warning.
Search for the name and inspect the source. A source assessment uses name and scope
heuristics. Compiler classification improves some boundaries. Neither
mode provides a whole-project call graph.

### Check why a name appears

Try [the trip exercise](function-results.md) to see how `duration` can
depend on `Nat.days` even when its input has type `Meter`. The exercise
also covers an explicit fee and a seat number in a constructor.
[Trace a fare and a seat](returned-collections.md) to follow a function
inside an option, a method on its result and a row stored in a record.

In `seats (fee := 3)`, `fee` names an input. In `seats (fee := fee)`,
the second `fee` can refer to a definition in this file. Only the second
call can create that dependency. A definition used solely to construct
a proof of payment should never add a link.

A list or array literal can also supply an input. In `[3, 5].cost` the
reader can look for `List.cost`, and in `#[3, 5].cost` for `Array.cost`.
In `rows[0].cost` the receiver is the element at index zero. If visible
syntax also defines square brackets for a different collection, the
source reader leaves the ambiguous literal unresolved.

Try these declarations together.

```lean
structure Frame where
  pixels : Nat

def Frame.add (f : Frame) (n : Nat) : Frame := ⟨f.pixels + n⟩
def add : Nat := 11
def advance (v : Frame) : Frame := v.add 2
def shadow (add : Nat) : Nat := add + 1
```

Select `advance`. Its signature names `Frame` and its body uses `Frame.add`.
Select the unrelated `add`. Neither the method call nor the parameter of
`shadow` refers to it. Changing proof steps alone should leave these links
unchanged.

For example, a branch `| some f => f.add 2` can also start with a local
proof such as `have _ok : True := by trivial` on its own line. The reader
skips the proof when finding the first program term. It keeps the written
types of program parameters and structure fields available for review.

A same-file link needs a declaration in scope at that point. A definition
can refer to a later member of its own `mutual` block. Elsewhere, a later
`def id` cannot change which function an earlier use of `id` meant.
A proof name in a different namespace has no bearing on that choice.
If two definitions share a name, follow the duplicate diagnostic first.
Saving the name in a local variable gives no new evidence about its type.

Source review checks local binders, named arguments and explicit receiver
types. It follows simple method chains, typed alternatives and short groups
of positional arguments. For example, if `start : Counter` and
`Counter.advance : Counter → Nat → Counter`, then `(start.advance 2).read`
can use `start`, `Counter.advance` and `Counter.read`. A partial application
such as `start.advance` still needs a number. A duplicate `start` leaves the
receiver ambiguous. Check any duplicate diagnostic before following a link.

An explicit proof argument also occupies a position. If `p.sign` takes
a proof of `True` and returns a `Pass`, both `(p.sign True.intro).value`
and `(p.sign (by trivial)).value` can link to `Pass.value`. Neither proof
adds a program link.

For a direct match on an argument of type `Option Counter`, the reader
can also identify `Counter.read` in `| some c => c.read`. This depends on
the written type and a simple pattern.

For a constructor in the same file, follow each field to the type it
declares. Suppose `Price.read` and `Count.read` both exist. In an equation
for a function of type `Price → Count → Nat`, the pattern
`| _, row => row.read` uses `Count.read`. In `| row, _ => row.read` it
uses `Price.read`. The name `row` has scope only in its own arm.

A field can supply a function, too. In `| .set (apply := f) (base := n) => …`,
a field of type `Nat → Nat` makes the argument of `f` a number. A field
of type `True → Nat` makes it evidence. A top-level function also called
`f` can have a different signature. **Uses** should include that function
only when the program refers to it. Check nested patterns, computed
types and constructors from other modules in Lean. The source reader can
leave such links open.

A method in a type can help compute a value. For example, in
`def load (i : Fin ([3].toll)) := i.val`, a method `List.toll`
computes the upper bound. **Uses** includes that method when the
list syntax and the declaration resolve unambiguously. An infix
notation such as `xs "[" a "]" ys` leaves the opening syntax for
a list unchanged. A term syntax that also starts with `"["` can
make the receiver ambiguous.

A Boolean method can serve two purposes. Suppose `List.inStock`
returns `Bool` and the value for `[1, 2]` is true. In
`def available := [1, 2].inStock` the method computes a value.
In `example : [1, 2].inStock := rfl` Lean treats the test as a
proposition. The assessment excludes that proof.

In `by all_goals exact price`, `price` can refer to a program.
`all_goals` and `exact` are tactics. If the program also defines
a number called `exact`, then `by exact (price + exact)` uses
both numbers.

An ordinary call to `next x` can refer to two program definitions even though
`next x => …` can introduce a tactic goal. A double backtick asks Lean to
resolve a name. A single backtick can create
a name literal without referring to an existing definition. Where several
different spellings identify the same declaration name, the viewer avoids
choosing one on the basis of its order in the file.

The [explicit trusted CLI mode](guide.md) can add or correct targets from
Lean's elaboration data. The report keeps references only at program
positions. **Compiler classified** concerns the declaration. Individual
links may still come from source analysis. Inference, macros, generated
helpers, aliases and calls through values can leave gaps in either mode.
Use a caller's source to check a link before acting on it. Rebuild both
sides of a comparison with the same version and mode, since the number
of links and connected groups can change cohesion findings.

Keep the original baseline when upgrading. A duplicate-body finding
(`CON003`) uses the program tokens as its identity. An older reader may
have kept the parentheses around a proof argument. Removing them can
turn a previous duplicate into a resolved finding and a new one at the
same line, even when the Lean file is unchanged. Scan the original
source revision with the new reader, save a separate baseline, and
compare the edited source against that baseline. This also makes
suggested file moves easier to interpret.

When a `where` helper receives a record, look at the value supplied
by its caller. In `go other where go row := row.charge 4` the method
belongs to the type of `other`. A parameter named `row` outside `go`
can have an entirely different type. For a helper with no written
parameter types, source analysis follows a single direct call with
simple names. A local binding or multiple calls can leave the link open.

A `unif_hint` command lets Lean use a constraint to guide type inference.
**Programs** gives the command its own row so that a name in the
constraint cannot create a link from the preceding program. Search for
a named hint by its declared name. A value whose type is the predicate
defined by that hint is a proof.

### When a tactic computes a value

In `(by exact sorry) + (1 : Nat)` the left operand needs a number. The
reader reports the unfinished calculation. In `fee (by exact sorry) + 1`
the tactic supplies an argument to `fee`. Its type determines whether it
counts. The same distinction applies to a method call like
`(by let tmp := box; exact tmp : Package).price …`. To find the method,
the reader tries `Package.price` first. If `Package` abbreviates `Boxed`, it can
then try `Boxed.price`.

The source reader recognizes a whole parenthesized operand next to
a spaced `+`, `-`, `*`, `/`, `%` or `^`. Custom syntax can give those
symbols a different meaning. A recognized competing definition in the
file or its scanned imports can leave the operand uncertain. Include
the modules defining your syntax in the scan. For projects you trust,
compiler mode can use Lean's answer after elaboration.

### Check coverage before comparing

**Files** includes a short summary of the first 100 declarations per file.
**Programs** covers the entire set. Recognized proofs are excluded. See
**Scope** for their ranges, unconfirmed checks and unclassified starts.

In **Scope**, use the arrows above the file list to review up to 100 paths
per page. **Review changes** separates missing files from added files.
Lists longer than 25 paths have independent search and paging controls.
Missing paths can explain fewer findings. When the path set changes, the
report withholds the score difference. See [reviewing saved evidence](saved-reports.md).

## When the same spelling changes meaning

Lean permits local names to shadow earlier ones. Compare these two definitions.

```lean
def count : Nat :=
  let True := Nat
  (show True from sorry)

def constant : Nat :=
  let Ticket : Prop := True
  let _proof := (sorry : Ticket)
  3
```

`count` still needs a number. The report points to `sorry` with `COR001`.
The hole in `constant` is evidence, so the program assessment ignores it.
The source reader follows short local aliases and written binder types.
Lean's type inference, imported notation and macros can go further. Use
the [trusted check](guide.md) only on projects you trust.

Run `python3 -m unittest tests.test_alias_matrix` in a development checkout
to exercise both roles under seven names, seven binding forms and eight
operand shapes. The compiler comparison needs Lean on the executable path.

### When a local name ends

Read the expression that introduces the name before using it to interpret
a later line.

```lean
def fee : Nat := 9

def total : Nat :=
  let amount := let n := 2; let fee := n; fee
  amount + fee

#guard total == 11
```

Only the final `fee` on the first line of the body uses the local value 2.
The next line uses the file's `fee`, so **Programs** links `total` to that
definition. A local alias for a proposition follows the same scope rule.

A default argument can contain its own local bindings. In
`def pickup (n : Nat := let fee := 2; fee) := n`, both occurrences of
`fee` belong to the default. Changing it to `(n : Nat := fee)` makes
`pickup` use the file's definition. A trailing `where` helper can also
take precedence over a parameter throughout the body.

### How a local type changes a link

```lean
abbrev Price := Nat
abbrev Paid := Nat
def invoice (base : Price) : let Paid := True; let Count := Nat; Paid → Count → Nat :=
  fun _ count => base + count
#guard invoice 3 True.intro 7 == 10
```

Open `invoice` in **Programs**. Under **Uses**, only `Price` should
appear. The result type introduces its own `Paid`. That name stays in
scope through `let Count` and the rest of the type. Renaming the local
`Paid` and its use to `Accepted` keeps the same dependency count, score
and gate decision.

A field starts a fresh type. When the next field uses the file's `Paid`,
that reference belongs in the report. A local declaration such as
`let Paid := Paid` also uses the outer name on its right side.

### Names that look like proofs

```lean
def cost (trivial : Nat) := open Nat in trivial + (sorry : Nat)
def evidence (ok : True) := open Nat in ok
def keep (ok : True) := let saved := id ok; saved
```

The first definition takes a number. The report points to the missing
number even though `trivial` is a common proof name. Both later definitions
return evidence for `True`, so neither contributes to a program score.
A local `open` applies only within its expression. For example, the comma
after a completed `by exists 3` in a pair can introduce the next component.

The same rule applies to a helper defined below its caller.

```lean
def serviceFee := 6

def invoice := «trivial» where
  «trivial» : Nat := serviceFee + (sorry : Nat)

def confirmed := check where
  check := let saved := ok; saved
  ok := True.intro
```

Search **Programs** for `invoice`. Its reference leads to `serviceFee`,
and the missing amount appears in **Correctness**. Replace `sorry` with
`3` and append `#guard invoice == 9` to check the total in trusted mode.
`confirmed` returns a proof through two helpers. Look for its range in
**Scope**. Changing the order of these two helpers leaves the result
unchanged.

### Which argument is missing?

Both calls to `cost` below contain `sorry`. To decide which one changes
the assessment, read the parameters of each `compute` from left to right.
The local `p` replaces the outer one.

```lean
def charge (p : Prop) : Nat :=
  compute Nat 3 (fun n => n + 6)
where
  compute (p : Type) (qty : p) (cost : p → Nat) : Nat := cost (by sorry)

def fixedCharge (p : Type) : Nat :=
  compute True True.intro (fun _ => 9)
where
  compute (p : Prop) (paid : p) (cost : p → Nat) : Nat := cost (by sorry)
```

In `charge`, `cost` takes a value of type `p`. **Correctness** points
to line 4. Replace `by sorry` with `qty`, since the number 3 was supplied
by the caller. Inside the generic helper, `p` could be any type.

In `fixedCharge`, `cost` takes evidence for a proposition. That hole
does not affect the program score. Replace the second `by sorry` with
`paid` to finish the Lean file. Check both totals with `#guard charge True == 9`
and `#guard fixedCharge Nat == 9` in trusted mode.

When checking a more complex example, look for the type of the entire
expression. In `(sorry : if b then True else False)` both branches are
propositions. In `(sorry : if b then Nat else Unit)` both branches require
a program value. A named condition such as `if h : b then …` introduces
a name for the test. The colon after `h` alone cannot tell you the
result type.

### Can a later parameter change the fee?

Read the type of `fee` at the point it appears.

```lean
abbrev Hours := Nat
abbrev Pass := True

def byTime (fee : Hours → Nat) (Hours : Prop) : Nat :=
  fee (by exact sorry)

def byPass (fee : Pass → Nat) (Pass : Type) : Nat :=
  fee (by exact sorry)
```

On line 4, `Hours` still means `Nat`. **Correctness** reports the
unfinished number on line 5. On line 7, `Pass` still means `True`,
so the proof on line 8 has no effect on the score. Renaming the two
later parameters leaves both results unchanged.

Replace the first `by exact sorry` with `3` and the second with
`True.intro`. In trusted mode, check both prices with these additions.

```lean
#guard byTime (fun n => n * 3) True == 9
#guard byPass (fun _ => 9) Nat == 9
```

### Finding the unfinished calculation

```lean
def checkout : Nat × Nat := let _ok := show True from sorry
  (show Nat from (have price := sorry; price), 4)
```

The first `sorry` supplies evidence for `True`. The second supplies a
number. The report points to line 2, column 33. Replace that second
`sorry` with `10` and the program error clears. The proof still needs
work before the whole Lean file is complete.

The reader also checks which operators are in scope. A colon that belongs
to a locally opened operator has no bearing on whether the left side is
a proof. Outside the open expression, an ordinary type annotation still
follows the usual spacing rules.

### Which input does the pipeline supply?

Try this file and change just the type of the parameter to `Nat`.

```lean
def amount : Nat :=
  let process := fun (_ : True) => 8
  3 + ((by exact sorry) |> process)
#guard amount == 11
```

Both versions return 11. With `True`, the pipeline supplies a proof.
With `Nat`, it supplies a missing number. In the second report, `COR001`
points to line 3, column 18 even though `process` ignores its input.
Replace `by exact sorry` with `5` to clear that error. The guard alone
cannot tell you that the program has an unfinished input.

The same distinction matters for a record field, a section variable or
a function returned by a partial call. Check the type at the point where
each parameter is introduced. A `let` inside that type can change the
meaning of a name for just the remaining parameters. If the reader cannot
resolve an argument, check the coverage note and the original source.

### Which argument is still missing?

A named argument can supply a later input first. Read the local function
that remains after Lean has filled the named arguments and defaults.

```lean
def charge (price : Nat) (_ok : True) (fee : Nat := 2) := price + fee

def subtotal : Nat :=
  let fixed := charge (fee := 3)
  let approved := fixed (_ok := True.intro)
  approved (by exact sorry)

def postage : Nat :=
  let fixed := charge (price := 7)
  fixed (by let _paperProof := 1; exact sorry)

#guard postage == 9
```

In `subtotal`, `fixed` sets the fee to 3. The next line supplies the proof.
The only input left is the price, so `COR001` points to line 6, column 22.
In `postage`, `fixed` sets the price to 7. Lean takes the default fee of 2
and leaves only the proof. The guard checks the result of 9.

Replace the first `by exact sorry` with `7` and add `#guard subtotal == 10`.
Both calculations now have their input values. The proof in `postage`
is still unfinished, and Lean can warn about it.

The source reader follows short local calls with written argument names.
Some imported signatures omit default information. A partial call with
those inputs may remain uncertain. Inspect the coverage note before
using a clean source report as evidence.

### What changes when you save a function?

Lean can fill a default as soon as you bind a function to a local name.
Save this example as `Fees.lean` and run `lean-assess scan Fees.lean`.

```lean
def charge (ok : True := True.intro) (value : Nat) := value
def receipt (price : Nat := 3) (_ok : True) := price
def payment : Nat :=
  let price := charge
  price (by exact sorry)
def accepted : Nat :=
  let confirm := receipt
  confirm (by let _coachCode := 1; exact sorry)
#guard accepted == 3
```

Both calls end in `sorry`. Only `payment` is missing a program value.
Lean fills `ok` when it binds `price`, leaving the number to supply.
`COR001` points to line 5, column 19. Replace `by exact sorry` there
with `7` and add `#guard payment == 7` to check the repair.

In `accepted`, Lean fills the price with 3 when it binds `confirm`.
The remaining argument is a proof. Changing only that proof leaves the
score unchanged. A direct call such as `receipt 5 True.intro` can still
set the price. Writing `let confirm := @receipt` also keeps both inputs
available for the next call.

A named argument can determine an earlier input through its type. For
example, when a parameter has type `Fin n`, providing a named value of
type `Fin 4` can determine `n`. A reference to `n` only in the default
expression does not determine it.

### Does a named proof change the price?

Save the following program as `Ticket.lean`.

```lean
def surcharge : Nat := 8

def fare (capacity : Nat) (seat : Fin capacity)
    (_front : seat.val < 3) (_paid : True) : Nat :=
  capacity + seat.val

def total : Nat :=
  let quote := fare (_front := (by decide : (1 : Fin 4).val < 3))
  quote (by let _record := surcharge; trivial)

#guard total == 5
```

The type of `_front` identifies seat 1. That seat belongs to `Fin 4`,
so Lean also knows the capacity. The only remaining input to `quote`
is `_paid`. In **Programs**, select `total` and check **Uses**.
Only `fare` contributes to the calculation. The proof mentions
`surcharge`, but the price is still 5.

Try enforcing at most one dependency. Save `dependencies = 1` in
`limits.toml` next to the program. Run the command from that folder.

```sh
lean-assess scan Ticket.lean --config limits.toml --min-dimension cohesion=100
```

Cohesion is 100. Now replace the line starting with `quote (by` with
`  surcharge + quote True.intro` and change `5` in the guard to `13`.
The second run shows a second dependency on `surcharge`, reports
`COH003` on `total` and exits with code 1. The score reflects the
one-dependency limit you chose. Both versions compute their stated prices.

A source scan follows the names in the written types. Lean may insert
additional arguments when it elaborates a type. For example, in
`(n : Nat) (k : Nat := n) (valid : k = k)`, setting `k` alone leaves
`n` free. A named proof of `k = k` can determine both inputs because
Lean retained the default in the type of that equality. An explicit
`@Eq Nat k k` supplies a different type. For trusted code, use
`--trusted-lean` to confirm an unfamiliar case.

### Which part of a power determines the price?

Save the following as `Rides.lean`. A weekend rate is two cubed.
The other rate defaults to the base. The agreement fixes both rates at 8.

```lean
def fare (weekend : Bool) (base : Nat) (rate : Nat := base)
    (agreed : (if weekend then 2 ^ (3 : Nat) else rate) = 8)
    (approved : True) (fee : Nat) : Nat :=
  base + rate + fee

def trip (weekend : Bool) : Nat :=
  let confirm := fare weekend
    (agreed := (by cases weekend <;> rfl : (if weekend then 2 ^ (3 : Nat) else 8) = 8))
  confirm (by exact sorry) (by exact sorry)
```

```sh
lean-assess scan Rides.lean --fail-on error --bundle before-ride
```

The `Nat` annotation in `2 ^ (3 : Nat)` fixes the exponent. Lean can
still infer the type of the base from the other branch. In this example
that type carries the default. When `confirm` is saved, Lean has enough
information to fill in the base and rate. Only an approval and fee remain.

Expect one `COR001` at line 9, column 38. The first `sorry` stands for a
proof of approval. The second stands for money. Replace line 9 with the
following and add the two checks.

```lean
  confirm (by exact sorry) 5

#guard trip false == 21
#guard trip true == 21
```

```sh
lean-assess scan Rides.lean --baseline before-ride/report.json --fail-on error --bundle after-ride
```

Open `after-ride/report.html` to see the error marked resolved.
The two checks are counted in a source scan. To run them on this trusted
example, use `lean-assess scan Rides.lean --trusted-lean --fail-on error`.
Both trips cost 21. For another example of how the inferred type can
matter, see [the explicit price](#can-a-type-annotation-change-the-missing-input).

### Which field of a pair is missing?

Save this as `Fees.lean`. A shipment has an approval and a charge. The
function returns the charge. Both fields of its entry contain `sorry`.

```lean
def batchStamp := 8

def relay {α : Sort u} (_stamp : Nat) (item : α) : α := item

def invoice (paid : True) (charge : Nat)
    (_entry : PProd.mk (relay batchStamp (by exact sorry)) (id sorry)
      = PProd.mk paid charge) : Nat := charge
```

```sh
lean-assess scan Fees.lean --fail-on error --bundle pending
```

Open `pending/report.html`. Expect one `COR001` at line 6, column 64,
inside `id sorry`. The corresponding field on the right is `charge`,
a `Nat`. The first field corresponds to `paid`, a proof. In **Programs**,
`invoice` has no link to `relay` or `batchStamp` because it uses both
only in that proof.

Replace `id sorry` with `id charge`. Leave the first `sorry` alone.
Add this check at the end of the file.

```lean
#guard invoice True.intro 14 rfl == 14
```

```sh
lean-assess scan Fees.lean --baseline pending/report.json --fail-on error --bundle settled
```

The error is resolved. You can confirm the calculation with `--trusted-lean`
on this example. Only enable that flag on code you trust. The source
reader can match corresponding positions in ordinary equalities involving
core constructors such as `PProd.mk`, `PLift.up` and `Option.some`. With
heterogeneous equality (`HEq`), the two sides can have different types.

Try replacing just the `paid` on the right of the original equality
with `(let ⟨charge⟩ := PLift.up paid; charge)`. Inside the parentheses
`charge` names the unpacked approval. Outside, `charge` still names the
price. The same single error stays at `id sorry`. Renaming the unpacked
field to `note` leaves the result unchanged.

### Which value does the caller still owe?

Save this example as `Credit.lean`. Both functions return an amount. Each
`finish` has just one input left, and the two inputs have different jobs.

```lean
def matchesRate {α : Sort u} (x y : α) : Prop := x = y

def quote (base : Nat) (rate : Nat := base)
    (fixed : (rate) = 7) (approved : True) : Nat := base + rate

def refund (sent : True) (paid : True := sent)
    (fixed : matchesRate paid True.intro) (amount : Nat) : Nat := amount

def charge : Nat :=
  let finish := quote (fixed := (rfl : 7 = 7))
  finish (by let _proofNote := 1; exact sorry)

def credit : Nat :=
  let finish := refund (fixed := (by rfl : matchesRate True.intro True.intro))
  finish (by exact sorry)

#guard charge == 14
```

```sh
lean-assess scan Credit.lean --fail-on error --bundle before
```

The command exits with code 1. Open `before/report.html` and look for
`COR001` at line 15, column 20. In `credit`, the named argument identifies
the earlier inputs to `refund`. The remaining argument is the refund amount.
In `charge`, the remaining argument is a proof of approval. The note in
that proof and the first `sorry` stay out of the findings.

Replace line 15 with `  finish 7` and add `#guard credit == 7` at the end.
Run the comparison from the same directory.

```sh
lean-assess scan Credit.lean --baseline before/report.json --fail-on error --bundle after
```

The second command exits with code 0 and shows the missing amount as
resolved. The first proof is still unfinished. A passing code assessment
says nothing about whether that proof is complete.

The source reader recognizes common comparisons, arithmetic, type
annotations and helpers whose input directly determines a type argument.
Changing `(rate) = 7` to `rate = 7` leaves the result unchanged. A helper
with its own notation, an inferred coercion or a type computed by a
metaprogram can change the inputs Lean supplies. Use the matching Lean
toolchain to confirm those cases on a trusted project.

### Can a type annotation change the missing input?

Start with the repaired `Credit.lean` above. In `quote`, change the type
of `fixed` to `id (a := rate) = rate`. Leave `charge` as it was. Lean
infers the type of `a` from `rate`, including its default. Supplying
`fixed` as in `charge` determines `base`. The only input left for
`finish` is the approval proof.

Now change that type to `id (a := rate) (α := Nat) = rate` and replace
`charge` with this version.

```lean
def charge : Nat :=
  let finish := quote (fixed := rfl)
  finish (by exact sorry) (by let _proofNote := 1; exact sorry)
```

Here `Nat` is explicit. Lean still needs the base price. Set aside
`#guard charge == 14` while that price is missing, since Lean cannot
evaluate the charge yet. Scan the file. Only the first `sorry` in
`charge` should produce `COR001`. Replace `(by exact sorry)` with `7`
and restore the guard. The charge is 14 again. You can
[compare the reader with Lean](sources.md#named-arguments-and-local-functions)
on related examples, including [comparisons in saved functions](sources.md#local-patterns-and-comparisons).

### Is the second error new?

Save a baseline for this file as `Ledger.lean`.

```lean
abbrev Clear := Nat
def invoice (amount : Nat) : Nat :=
  let f : let Units := Nat; let Clear := True; Units → Clear → Nat := fun a _ => a
  let x : Clear := (by exact 0)
  let pending : Nat := by exact sorry
  f amount True.intro + x + pending
```

```sh
lean-assess scan Ledger.lean --bundle before
```

Now change just `exact 0` to `exact sorry` on line 4 and compare.

```sh
lean-assess scan Ledger.lean --baseline before/report.json --fail-on error
```

The check fails with one **new** error at line 4, column 30. The error
at line 5, column 33 is **retained**. In the type of `f`, `Clear` means
`True`, so `f` accepts a proof as its second argument. On the following
line, `Clear` means `Nat` again. Review the link from `invoice` to the
file's abbreviation in **Programs**. Restoring `0` clears the new error.
The older error still needs a value.

### When imports change the answer

If a field or a symbol could return either a proposition or data, check
which module defines it. Try this short example in a working copy.

```lean
structure Locker where
  fits : Nat → Prop
  Space : Nat → Type

def small : Locker := ⟨fun n => n ≤ 8, fun n => Fin (n + 1)⟩
example : small.fits 3 := by sorry
example : small.Space 3 := by sorry
```

Only line 7 needs a program value. The first field asks for evidence.
The second asks for an element of `Fin 4`. Replacing the last `by sorry`
with `⟨2, by decide⟩` supplies the missing number. The example on line 6
still needs a proof before the Lean file is complete.

For your own project, include the defining module in the scan. Check
the source roots in **Scope** and the namespace opened at the use.
The reader can follow simple typed record values, chains of fields,
aliases, compositions, direct calls and many scoped operators. It also
knows a [pinned CSLib interface](sources.md#cslib-program-boundaries).
A version mismatch, user-defined instance or more complex macro can
change the interpretation. Check a disputed case with the matching Lean
toolchain if the entire project is trusted. A source-only result is
evidence for review, never authority to remove an implementation.

### Which value is missing after a map?

Save the following program as `Rates.lean`. A delivery service stores an
optional rate. Its driver enters the distance first, so `reorder` adapts
the original rate to that order.

```lean
abbrev Rate := True → Nat → Nat
abbrev ByDistance := Nat → True → Nat
def van : Rate := fun _ miles => miles + 3
def reorder : Rate → ByDistance := fun rate miles ok => rate ok miles
def current : Option Rate := some van

def estimate : Nat :=
  ((current.map reorder).map (fun charge => charge sorry sorry)).getD 0
```

```sh
lean-assess scan Rates.lean --fail-on error --bundle pending-rates
```

Open `pending-rates/report.html`. In **Programs**, follow `estimate` to
`reorder`. The result type `ByDistance` takes the number first. **COR001**
points to the first `sorry` on line 8, column 52. Replace `charge sorry sorry`
with `charge 6 sorry` and check the saved result.

```sh
lean-assess scan Rates.lean --baseline pending-rates/report.json --fail-on error
```

The missing distance clears. The remaining `sorry` supplies a proof.
Finish the Lean file with `charge 6 True.intro` and append
`#guard estimate == 9`. Run `lean Rates.lean` to check the calculation.

A program can use a local name like `id` for a different operation.
Read its type before assuming the inputs stayed in the same order.
When a custom method or an overloaded operator leaves the result type
unclear, the source reader may omit a link. Check the original program
with Lean in a trusted project before relying on that part of the graph.

### Does a branch construct the input or the result?

In the [parcel count exercise](record-inputs.md), the function returns a
receipt with a proof in its first field. Follow the call to its input
type and the first field is a number. Try repairing that number while
leaving the proof unfinished. The saved comparison shows what changed.

### Why does the report flag just one missing input?

Save this as `Prices.lean`. Each price needs approval and a distance.
The list holds functions. The calculation calls each one and adds up
the results.

```lean
abbrev Price := True → Nat → Nat
def express : Price := fun _ miles => miles + 3

def today : Nat :=
  let rates : List Price := [express]
  (rates |>.map (fun rate => rate sorry sorry)).sum
```

```sh
lean-assess scan Prices.lean --fail-on error --bundle pending-prices
```

Open `pending-prices/report.html` and look for **COR001** in `today`.
The finding points to the second `sorry`, at line 6, column 41. Follow
`Price` in **Programs**. The first input is a proof of `True`. The
second input supplies the miles. Change just `rate sorry sorry` to
`rate sorry 6` and compare the new assessment with the saved one.

```sh
lean-assess scan Prices.lean --baseline pending-prices/report.json --fail-on error
```

The error gate now passes. Lean still warns about the proof. To check
the price, change the call to `rate True.intro 6`, add
`#guard today == 9` on its own line and run `lean Prices.lean`.
The distance determines the charge. Providing evidence for the same
trip leaves the charge unchanged.
