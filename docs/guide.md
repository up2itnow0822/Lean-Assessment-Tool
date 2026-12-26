# Assessment guide

## A five-minute review

From the repository root, start with the included examples.

```sh
lean-assess examples --bundle review-a
lean-assess examples/Dispatch/Queue.lean --min-score 95
lean-assess examples/Dispatch/Review.lean --fail-on warning
```

The first command writes five files. Open `review-a/report.html` in a browser.
Choose **Correctness**, then **Partial data access**. The code calls
`queue.head!` without checking that the queue is nonempty. In the separate
`Queue.lean` example, `nextLabel` returns `Option String` and calls
`queue.head?`. The caller must decide what an empty queue means. Replacing one
method with the other requires updating the return type and callers.

The second command passes. The third exits with 1 because the example contains
deliberate warnings. A proof at the end of each example is excluded. See **Scope**
for the recognized proof line ranges. Select **Files** to inspect per-file scores,
declaration names, explicit references and local imports.

Choose [**Programs**](programs.md) for the complete list, visibility
filters and links in both directions. Try the [telescope workshop](workshop.md)
to compare a source review and explicit executable requirements.

## Try a repair in the browser

Run `lean-assess serve`, visit the displayed loopback address, and choose
**New assessment**. Upload the two files in `examples/Dispatch` or paste a
program. **Revise code** reopens your working copy. **Edit at line** selects
the source of a specific finding. A selector switches files without losing edits.
**Cancel** leaves the last assessment intact.

Choose **Compare revision** to recheck the complete set against the last
successful submission. The change filter isolates new or retained observations.
**Review changes** lists resolved observations with their earlier paths, rules
and line numbers. The next comparison uses the latest successful result.
A separate new assessment starts with a blank editor and clears the comparison
on submission. Escape closes a dialog without submitting.

The working copy is kept in tab memory. Before closing or reloading the page,
submit your edits with **Compare revision**, then use **Export**. Under
**Working copy**, download `LeanWorkingCopy.lean` for one pasted or individually
selected file. Several files or a folder produce `LeanWorkingCopy.zip`.
This explicit download includes all submitted
text, even proofs, comments and literals. It can contain secrets. Move files
into your own project only after reviewing them.

Individual file selection and drag and drop use filenames alone. Choose files
with distinct names. Pasting or selecting files individually requires nonempty
UTF-8 source. The browser can drop a byte order mark or normalize line endings.

Exported HTML and JSON contain the assessment, projected excerpts and comparison.
Keep the source separately. Use [**Open report**](saved-reports.md) to inspect
saved JSON up to 64 MiB. Standalone HTML also works offline.

## Review a project folder

If two modules are both named `Basic.lean`, their directory names matter.
`import East.Basic` should find `East/Basic.lean`, even when the same project
contains `West/Basic.lean`.

1. Choose **New assessment** and **Choose project folder**. Pick the directory
   containing `East` and `West`. This is the root of the review. The browser
   may ask you to allow access to its contents.
2. Check the file count and use the selector to inspect relative paths and
   source text. No source is sent on selection. If the wrong files appear,
   choose another folder, clear the selection or close the dialog.
3. Choose **Assess code**. The selected sources go to your local server.
   **Files** shows the program links and **Scope** lists proof exclusions.
   A finding opens the corresponding file when you choose **Edit at line**.
4. Choose **Compare revision** after editing. **Export** → **Working copy**
   saves a ZIP with the submitted relative paths, even for a single file in
   one subfolder. Unchanged UTF-8 files keep their byte order marks and line
   endings. The editor can normalize line endings in files you change.

The selected folder's own name is left out of paths. Only files whose names
end in `.lean` are read. Empty modules stay in the file list and score no
units. Hidden entries starting with a dot, including `.lake` and `.git`,
and the directories `node_modules` and `__pycache__` are skipped. The skip
count refers to files the browser supplied. It can omit hidden entries that
the browser itself filtered. Other files such as `lakefile.lean` are included.
This is a source working copy. It omits non-Lean assets, configuration and
build products. Keep the original project.

The folder picker needs browser support for directory selection. The request
limit is 2 MiB including JSON encoding and the prior finding list. Select up
to 100 Lean files. A failed selection leaves the previous editor contents in
place. Use the [CLI](#repository-paths) for larger projects, unusual source
directories, explicit exclusions or symlink checks. You can open the CLI
report in the browser without selecting the project again.

Paths must fit 240 Unicode characters. For a ZIP, use distinct portable names
of up to 255 UTF-8 bytes per component. Avoid names starting with a dot, space
or hyphen, trailing spaces or periods, device names, control characters and
characters reserved on Windows. For example, `Lib/One.lean` and `lib/Two.lean`
disagree on the spelling of the same directory on some systems. Case and Unicode
aliases, file and directory conflicts and absolute paths are rejected.
The browser checks folder names and filenames against both its own Unicode
version and the local server’s before replacing your draft. If either runtime
doesn’t recognize a character, use the CLI to assess the original file.

## What counts

The scanner recognizes comments, quoted names, strings and interpolation. It tracks
commands, namespaces and visibility, then removes recognized proof regions.
The same projected tokens feed rule checks, line counts, fingerprints and excerpts.

| Construct | Treatment |
| --- | --- |
| Data-producing definitions, examples, instances and tactic blocks | Assess |
| Structures and inductives carrying data, syntax extensions and recognized execution commands | Assess |
| A predicate defined by `def P (x : Nat) : Prop := x = 0` | Assess its definition |
| Theorems, recognized lemma aliases, named evidence of `P 0` | Exclude |
| Proof fields in recognized local records, `Fin`, subtypes and optional indices | Exclude the evidence, retain the data and its defaults |
| Proof arguments of recognized checked getters and explicit indexing bounds | Exclude the proof, retain the lookup |
| Predicate parameters with an explicit `Prop` result | Recognize evidence of their applications, including shared and higher-order binders |
| Termination and decreasing hints | Exclude from programming metrics |
| Built-in `html%{…}` and ProofWidgets `jsx%{…}` text, comments, tag names and literal attributes | Treat as data. Inspect Lean expressions inside content and attribute interpolations |
| [Executable `#guard` checks](assertions.md) | Count separately. In trusted mode, report program failures at the check |
| Local `open … in` and `set_option … in` | Keep the expression attached to its declaration after an assignment, arrow or common operator. A missing operand can trigger `COR005`. |
| [Verso documents](documents.md) in `#doc`, `#docs` and `verso` terms | Mark the start line, skip the body and resume after bounded documents |
| No program declarations | Report null scores, displayed as N/A |

Lean can use a Boolean as a proposition in type position. This distinction
matters in a worksheet that mixes programs with claims about their results.

```lean
def inStock (units : Nat) : Bool := units != 0
example : inStock 3 := by rfl
example : let units := 4; inStock units := by rfl
example : Bool := by exact sorry
```

The definition and the last example count as programs. The two intervening
examples supply proofs. The last line has an unfinished program. Changing
either proof should leave the review unchanged.

The source review also recognizes some proof types that Lean infers.
A nonempty structure or class whose fields all demand evidence can itself
be a proposition. An explicit `: Type` or a field such as `count : Nat`
keeps it in the program. A named constructor can precede these fields.
Fields are read from left to right. A field of type `Prop` supplies a
proposition. A later field requiring that proposition supplies evidence.
Quantified fields, named constructors, explicit `Sort 0` and directly
recognized parents can determine the result. Field order is used only
when the scanner has a complete description of the record.
The scanner uses visible types to look up calls such as `i.active`
and `i.1.active`. It also inspects the last relation of the standard `Trans`
class. A relation that returns `Nat` carries data, while `Eq` returns
`Prop`. Indirect definitions, inherited fields and type class search may
require the compiler.

Source review recognizes simple typed declarations, local `let` bindings,
direct type arguments such as `@id Bool true` and standard Hoare triples
such as `⦃P⦄ program ⦃Q⦄`. Simple notation declared earlier in the same file
can identify a proof when its expansion directly applies a known predicate.
A `local` notation ends with its enclosing scope. An `open scoped` command
can reactivate simple notation in a named namespace. The scanner uses
[operator and operand precedence](judgments.md) to distinguish a proof
from a program that takes a proposition as an input. It keeps conflicting
recognized interpretations in review. The scanner does not load
user parsers, elaborate type classes or reconstruct arbitrary precedence,
overloading and macro expansion. A proof can be counted as code or a
program can be excluded. Inspect the reported ranges and use the compiler
on trusted sources when the distinction matters.

Like `#eval`, `#html` evaluates an expression. Both commands receive a review
notice about execution and their expressions are assessed. Source review
never evaluates either command. For a local parameter `html` and a record
operand, the scanner can recognize `html%{ value := 2 }` as ordinary modulo.
An explicit import of `Lean.Data.Html` takes priority. Aliases and indirect
imports can still make custom notation ambiguous. Ordinary HTML content
and attribute interpolations expect data. A ProofWidgets component with a
capitalized tag can expect a proof in a property. The source scanner leaves
an untyped tactic there uncertain.

A program unit is one recognized command, including an anonymous instance or
evaluation command. Line counts use lines with surviving token starts. Newlines
within a removed proof do not split a logical program line. Findings retain
physical line numbers and one-based Unicode code-point columns. End columns are
exclusive. A multiline literal is represented by its first line for line metrics.
Excerpts hide comments, string and character contents, numeric tokens and
recognized Boolean constants. Some labels and syntax can still reveal values. A Unicode direction
control on a program line can still trigger a security observation.

The declaration’s `end_line` reaches the last line of its final retained token,
even when that token spans several lines. For example, in
`html%{<span title="sorry">Try {(sorry : String)}</span>}` the word in the
title is text. The value in the interpolation gets a correctness finding.
Only a working copy contains the unabridged original markup. As with other
literals, an excerpt omits text while a compiler diagnostic can quote it.

### Source review

Use `lean-assess .` from the module root for the best local import matching. The
scanner never invokes Lean, Lake or user macros in this mode. It recognizes the
pinned standard library's public predicate names, explicit local proposition
signatures and visible names along unambiguous imports in the selected files.
The default module roots are `.`, `src/` and `lib/`. Quoting preserves dots.
`import «A.B»` looks up `A.B.lean` and `import A.B` looks up `A/B.lean`.
Reports retain each import's original spelling and position. The scanner
reads no external dependencies. Set [source directories](#source-directories)
for other library layouts. Each `import` takes one name. The module graph
counts direct links between files containing programs.

In a `module` file, `public import` forwards public names. An ordinary
import keeps them local. `import all` can also make private names available
to an implementation. Public signatures use the public names. Legacy
files forward ordinary imports. Cycles interrupt this lookup.

For a [reviewed operation](references.md), inspect both the source
spelling and the declaration named in the finding. For example, after
`open List renaming head! → firstItem`, the warning on `firstItem xs`
identifies `List.head!`. Passing a parameter named `firstItem` to
another function can introduce an unrelated local value.

A nearer data type `Runner.Available : Nat → Type` can shadow a predicate
`Available : Nat → Prop`. Lookup follows relative opens, selective lists,
`hiding`, `renaming`, `open … in` and simple chains of `export`. An alias
requires access to its original declaration. A definition under `_root_`
keeps the surrounding scope for its type. Ambiguous names, generated aliases
and custom commands can still require trusted compiler review.

Source mode recognizes explicit field types in a local record or visible
selected source. A named field can come from a parent. With one known
explicit structure parent, the first constructor argument can itself be
a record. For classes, implicit parents or multiple inheritance, the
reader can use known labels even when the order of arguments is unclear.
An inherited name can also set the type of a later field. To refer to a
global declaration with the same spelling, use the `_root_.` prefix.

The [parcel count exercise](record-inputs.md) shows how a conditional
can supply a record whose fields have a different order from the
enclosing result. The reader follows the input of a known call through
the branches. It can also use an explicit type or a named record update.
For `{h : True // True}` both fields are proofs. For `{n : Nat // True}`
the first field is a number.

In a [loop that keeps the highest reading](loops.md), the initial
value determines the record type of later assignments to the same
mutable name. A field label or a named argument with the same spelling
belongs to its own record or call.

Inside a list, optional value or pair, the expected type of each member
can identify the fields of an anonymous constructor. For example, in
`[4, 7].get ⟨0, by decide⟩` the index stores a number and a proof of
the bound. Only the number contributes to the assessment. A local
function named `some` can have different inputs from `Option.some`.
The reader uses a visible local declaration first.

A fallback can supply its own context. If `crates` is a `List Delivery`,
`crates.headD ⟨sorry, sorry⟩` needs a `Delivery` even when the result
has no written type. In the parcel count exercise the first blank
holds a number. Test with the empty list to exercise this fallback.

An unrecognized field type can leave an uncertain region in the report.
Inspect these regions before using a score to make a decision.

The [fare and seat exercise](returned-collections.md) follows a function
inside a returned option and a row number inside a record. Source mode
also recognizes nested constructors for fixed-width integers and direct
elements of standard list, array and vector literals. Custom notation can
change their meaning. Method detection is limited to
[known receivers and supported function inputs](function-inputs.md).
A getter can return a function. In `xs.head h n`, `h` proves the list
has an element and `n` is an input to that element. A method on
`(xs.head h n)` may have different arguments from a method on `(xs.head h)`.
Inside `xs.map (fun x => x.fee ...)` the reader can use the declared
element type of `xs` to identify `fee`. For a left fold, the element
follows the accumulator. For a right fold it comes first. A new
binding of `x` can change the method in the rest of the callback.

A generic mapper, coercion or imported alias outside the visible
signatures can leave the method unresolved.

#### Which method prices the trip?

Save this example as `Rates.lean`. Both kinds of rate take a distance
and return a number. Their billing methods expect the inputs in
opposite orders.

```lean
abbrev Standard := Nat → Nat
abbrev Weekend := Nat → Nat
def Standard.bill (f : Standard) (_ok : True) (miles : Nat) := f miles
def Weekend.bill (f : Weekend) (miles : Nat) (_ok : True) := f miles + 10

def rates : List Standard := [fun n => n + 1]
def selected := (rates.map (β := Weekend) id).head (by decide)
def price := selected.bill (by exact sorry) (by exact sorry)
```

Run `lean-assess scan Rates.lean --fail-on error --bundle rates`.
Expect exit status 1. In `rates/report.html`, open **Programs**,
find `price` and follow **Uses** to `Weekend.bill`. Although `id`
keeps the same function, `β := Weekend` gives the output elements
the type `Weekend`. Saving one of those elements as `selected` keeps
that type. **COR001** points to the first `sorry` at line 8, column
38. The second blank is a proof.

Replace the last line with the following two lines.

```lean
def price := selected.bill 5 True.intro
#guard price == 16
```

Run `lean-assess scan Rates.lean --baseline rates/report.json --fail-on error`
to see the resolved finding. For this example you wrote and inspected,
run `lean Rates.lean` to check the result. The rate adds one to five and
the weekend charge adds ten. Source review alone does not run the guard.

#### Why do the two missing distances appear in different columns?

Open **Programs** and follow **Uses** from each fare to its `quote`
method. A function can have the same inputs and return value under two
type names. The method selected by Lean can still differ.

Save these lines in `Routes.lean`.

```lean
abbrev City := Nat → Nat
abbrev Coast := Nat → Nat
def City.quote (f : City) (_ok : True) (miles : Nat) := f miles
def Coast.quote (f : Coast) (miles : Nat) (_ok : True) := f miles + 20
def City.change (f : City) : Coast := f

def localRate : City := fun n => n + 2
def rates : List City := [localRate]
def first := (rates.map (·.change)).headD localRate
def second := (rates.map City.change).headD localRate
def localFare := first.quote (by exact sorry) (by exact sorry)
def coastFare := second.quote (by exact sorry) (by exact sorry)
```

Run `lean-assess scan Routes.lean --fail-on error --bundle routes`.
Both fares need a distance. The command exits with status 1 and writes
`routes/report.html`. Expect these two **COR001** locations.

| Fare | Method under **Uses** | Missing distance | Proof to exclude |
| --- | --- | --- | --- |
| `localFare` | `City.quote` | Line 11, column 57 | First argument |
| `coastFare` | `Coast.quote` | Line 12, column 41 | Second argument |

In `first`, Lean can defer the lookup of `·.change` until the fallback
`localRate` has fixed the element type to `City`. In `second`, the named
function `City.change` already has the result type `Coast`. The list
contains an element in both cases. The type of a fallback can matter
even when the program never takes that fallback.

Replace the two fare definitions and check the totals.

```lean
def localFare := first.quote True.intro 6
def coastFare := second.quote 6 True.intro
#guard localFare == 8
#guard coastFare == 28
```

Run `lean-assess scan Routes.lean --baseline routes/report.json --fail-on error`.
Both distance findings should be resolved. For this reviewed example,
`lean Routes.lean` also checks the arithmetic. The local rate adds two
to six miles. The coastal method adds twenty more.

If your code uses a custom mapper, an overloaded operator or an alias
from an unseen import, check the field under **Uses**. A missing link
can mean the reader lacks type information. Ask Lean to show the
inferred types with `#check first` and `#check second` in a trusted copy.

#### Why do three loose pieces and three boxes cost different amounts?

Save this example as `Packing.lean`. A box holds twelve pieces. The
warehouse has no stock records, so the first lookup will return the
lot supplied as its fallback.

```lean
abbrev Pieces := Nat
abbrev Boxes := Nat
def Pieces.price (n : Pieces) (_ok : True) (unit : Nat) := n * unit
def Boxes.price (n : Boxes) (unit : Nat) (_ok : True) := 12 * n * unit
structure Lot where
  checked : True
  count : Pieces

def stock : Array Lot := #[]
def lookup := stock.getD
def first := lookup 0
def lot := first ⟨(by exact sorry), (by exact sorry)⟩
def count : Pieces := lot.count
def single := (count : Boxes)
def bulk : Boxes := count
def looseCost := single.price (by exact sorry) (by exact sorry)
def boxCost := bulk.price (by exact sorry) (by exact sorry)
```

Run `lean-assess scan Packing.lean --fail-on error --bundle packing`.
Expect status 1. In `packing/report.html`, choose **Programs** and
follow **Uses** from each cost to the method that sets the price.

| Program | What is missing | COR001 location | Where the reader found the input order |
| --- | --- | --- | --- |
| `lot` | Piece count | Line 12, column 47 | Second field of `Lot` |
| `looseCost` | Unit price | Line 16, column 58 | Last argument to `Pieces.price` |
| `boxCost` | Unit price | Line 17, column 37 | First argument after the receiver in `Boxes.price` |

The check `(count : Boxes)` succeeds because both names abbreviate
`Nat`. Lean keeps the type it already inferred for `count`, so
`single` still has type `Pieces`. The declaration `def bulk : Boxes`
gives the new name its own type. To see this for yourself, run
`#check single` and `#check bulk` in a trusted copy.

Replace the lines starting at `def lot` with these lines.

```lean
def lot := first ⟨True.intro, 3⟩
def count : Pieces := lot.count
def single := (count : Boxes)
def bulk : Boxes := count
def looseCost := single.price True.intro 7
def boxCost := bulk.price 7 True.intro
#guard looseCost == 21
#guard boxCost == 252
```

Run `lean-assess scan Packing.lean --baseline packing/report.json --fail-on error`.
All three errors should be resolved. In a trusted copy, `lean Packing.lean`
checks both totals. Three pieces at seven each cost 21. Three boxes
hold 36 pieces and cost 252. If mixing up these units is a risk in
your own code, give them distinct structure types.

[Compare two ways to look up the quantity](function-inputs.md#why-can-the-same-lookup-produce-a-different-bill)
to see how the choice of method can change even when the number stays the same.

#### When does a declaration count as a proof?

An unparenthesized lambda used as a predicate argument, for example in a
`GetElem` instance, does not by itself turn an implementation into a proof.
For simple conditional and match result types, every branch must be recognized
as propositional for the definition to be excluded. Compatible constructor
shapes across the arms retain separate value and evidence positions.

In `def price : (True → Nat → Nat) → Nat := fun f ↦ f sorry 9`,
the declared type makes the first argument to `f` a proof. The
number is assessed. Writing `=>` in place of `↦` gives the same
result. The scanner also follows consecutive lambdas and direct
results of ordinary conditionals and equations. For a pair of
`Fin` values it can separate each number from its bound, even
when a later tactic supplies the bound. Inspect the excluded
ranges when the result type is inferred, hidden behind an alias
or constructed by a longer series of tactics.

In `Fin 8 × Fin 9`, both second fields are bounds. In
`Fin 8 × (Nat × Nat)`, the second component is an ordinary
pair. If a single tactic supplies both components, a missing
value in the ordinary pair still counts. A pipeline such as
`(left, right) |> convert` supplies input to `convert`. Its
output type alone cannot tell you which inputs are proofs.

A declaration such as `def count : Nat := false` produces **COR010** at
`false`. The example correction illustrates the type. Choose the actual
count from the program's requirements. The rule checks a single literal,
optionally parenthesized or returned by `by exact`, against an explicit
primitive result in `def`, `abbrev`, `opaque` and data-valued `example`.
It recognizes Boolean, character, ordinary or raw string, unit, integer and
decimal forms, including scientific notation and binary, octal and hexadecimal
integers. The supported types are `Bool`, `Char`, `String`, `Unit`, `Nat`,
`Int`, `Float`, `Float32`, `Rat`, the 8-, 16-, 32- and 64-bit signed and
unsigned integer types, `ISize` and `USize`.

Assumptions follow the default instances in Lean 4.38.0-rc2. Negative values
can be valid for unsigned machine integers. Generic targets such as
`Option String` and compound expressions are left to Lean. Visible local
instances and name rebindings conservatively suppress some warnings. For
example, `OfNat Bool 3` suppresses numeric warnings for `Bool` within its
recognized scope. This does not check each numeral's separate instance.
Other modules can define extra conversions, and the source engine does not
resolve every name or scope. The rule is advisory and never runs in trusted
mode. A real compiler error there is reported as COR006.

The grammar is extensible. Heuristics can miss aliases, inferred propositions,
complex tactic sequences, generated declarations, qualified projections,
re-exports through missing files and syntax defined in other packages. An ambiguous nested
tactic is usually skipped conservatively. The uncertainty count tracks detected
ambiguous exclusions. It cannot count every classification error. Missing or
malformed commands can disrupt later boundaries. Code with no observations can
still have type errors.

The delimiter check recognizes some simple syntax declarations earlier in
the same file. For instance, `syntax "piece%" "{" "(" num "}" : term` makes
`piece%{(4}` valid even though the parenthesis has no matching close. This
requires an unambiguous `name%` prefix, up to 16 parts, and a complete match
using literal punctuation and `num`, `ident`, `str` or `char` atoms. The rule
affects delimiter inference alone. Overloaded, imported, scoped and more
complex grammar can still lead to a false positive. In trusted mode the
tool skips this inference on a declaration recognized by
Lean with no program error there. A broken proof elsewhere does not change
that decision. A missing literal closure still produces a scanner diagnostic.
Lean reports mismatched tag names and other typing or syntax errors when
available. Source review does not validate HTML.

### Trusted compiler review

```sh
lean-assess --trusted-lean examples -f json -o typed.json
lean-assess --trusted-lake MyPackage --fail-on error
```

Use these commands only where you would already build the entire project. Both
can run arbitrary code. Lake uses the current working directory and existing
build products. Build imports first. A missing module or incompatible bridge
stops assessment with exit 2. The tool never silently downgrades to source mode.

The Lean bridge runs once per file. It reads declaration types, expected term
types, referenced operations, local variables and tactic goals. For structures, classes and inductives
with a declaration range it checks the result sort at the declared name.
Proof obligations left by a data tactic do not affect correctness. Errors
in retained code count as COR006. The source and formatting rules also run.

CLR006 follows explicit data parameters through the elaborated body, including
implicit tactic choices. It protects dependent signatures and defaults, skips
separate runtime implementations and defers when it cannot match a binder or
the program is unfinished. Check callers and proof dependencies before
removing a parameter. See the [examples](parameter-review.md).

The file-level `compiler` object records the compiler version, the number of
program units with declaration metadata, and unclassified information nodes.
Some commands lack declaration metadata by design. Failed elaboration can leave
recovery data incomplete. Malformed proofs may cause cascading diagnostics in
later code. The tool never reports proof quality, success or validity.

## Understand the scores

| Dimension | Default weight | Typical observations |
| --- | ---: | --- |
| Correctness | 30 | Incomplete programs, unchecked access, partial recursion, compiler errors |
| Conciseness | 12 | Repeated bodies or imports, redundant branches and bindings |
| Formatting | 10 | Whitespace, tabs, long lines, separator and operator spacing |
| Security | 20 | Unsafe operations, foreign calls, process launches, load or removal APIs |
| Clarity | 16 | Public documentation, result types, parameters and decision counts |
| Cohesion | 12 | Import cycles, disconnected groups and wide reference surfaces |

For every finding, multiply the severity cost by the confidence factor. Errors
cost 45 points, warnings 12 and information 4. High confidence multiplies by
1.0, medium by 0.8 and low by 0.5. Add the costs within each dimension.

1. Divide the sum by the larger of 1 and the number of program units divided by 5.
2. Round the [exact deduction](function-inputs.md#scores-at-a-threshold) to the nearest integer with ties to even. Subtract it
   from 100, with a floor of 0. A dimension containing an error is capped at 55.
3. Take the weighted mean of these six scores and round the same way. An error
   caps the overall result at 69. Empty program scope has no numeric score.

For example, two high-confidence security warnings in six units cost 24 points.
The divisor is 1.2, so the security result is 80. Per-file and project scores
are computed independently from their own units and findings. The project score
is therefore sensitive to project size. A severe problem can be diluted by a
large codebase. Read the error list, per-file results and regression gate too.

These weights and caps are transparent review policy, with no claim of
statistical calibration or predictive accuracy. No security finding establishes
an exploit. A program can be correct and still have an intentional trust boundary.

### How to use a score of 91

Run `lean-assess examples` from the checkout. The two files score
**91** overall under the default policy. All nine findings are in
[Review.lean](../examples/Dispatch/Review.lean). The two proofs are
outside the assessment. Start with the unchecked conversion and the
empty queue case. Both can affect a caller.

| Dimension | Sample | Decision for the reviewer |
| --- | ---: | --- |
| Correctness | 92 | What should `first []` return? Consider the `Option String` contract of [nextLabel](../examples/Dispatch/Queue.lean) and test the caller before changing the return type. |
| Conciseness | 97 | `active` can return `flag` directly. Check both Boolean inputs. |
| Formatting | 97 | Write `(n : Nat) : String` in `stamp`. Whitespace can change a style score even if the compiler accepts both versions. |
| Security | 80 | `unsafeCast` bypasses the type system. If the intent is to encode a Boolean as zero or one, make that mapping explicit and remove the need for `unsafe`. |
| Clarity | 87 | Four public functions lack documentation. Explain the input contract and exceptional cases, then check that another reader can predict their behavior. |
| Cohesion | 100 | No rule fired. Neither file reaches the default eight-definition threshold for disconnected groups. Review the responsibility of each module before inferring that its API belongs together. |

Compare scores on the same files with the same policy, evidence mode
and engine version. For a different project, start with individual
findings and test representative inputs. The [research
notes](sources.md#how-to-interpret-the-measurements) explain why
a high score alone cannot establish quality.

[Repair the dispatch example](dispatch.md) to see why. The exercise
clears all nine findings and then introduces a wrong result that
only a trusted assertion detects. The [five recorded
runs](evidence/v1.18-walkthrough.json) include the exact commands.

### Read the score with the findings

A single partial access in 36 program units can yield 99 for correctness
and a weighted overall result that rounds to 100. With a clean baseline
and `--fail-on warning`, that one new warning still exits 1. The HTML panel
shows **Gate failed** beside the 100. Look below the dimension scores for
the failed condition, then filter to **New**. A score can also be unavailable
when the input contains only proofs. Setting a positive minimum in that
case fails the gate without assigning a score to the proofs.

When no gate fails, the panel shows the count at the highest severity present.
The tally by the findings includes all severities. A clean assessment and an
empty program scope have distinct labels. Use Tab to focus any of the six
dimensions. Enter or Space selects that filter. Press again to clear it.
The score buttons preserve the search, severity, file and change filters in
Findings. **Clear file filter** removes the file restriction alone. **Clear
filters** resets the whole selection. A comparison calls attention to new
findings even if the score stays level.

## Configure a project

Pass an explicit TOML file. The scanner ignores configuration it merely discovers.

```sh
lean-assess . --config policies/default.toml --min-dimension correctness=90
```

Copy [the default policy](../policies/default.toml) and adjust it for your team.
A partial weights table overrides just the named weights. Every weight must be
an integer between 1 and 1,000. There is no requirement to total 100.

| TOML field | Default | Allowed range | Trigger |
| --- | ---: | --- | --- |
| line_length | 100 | 20–1,000 | Visible width exceeds limit |
| declaration_lines | 50 | 1–10,000 | Program lines exceed limit |
| decisions | 12 | 1–1,000 | Branch, loop, alternative and Boolean decision tokens exceed limit |
| parameters | 6 | 1–100 | Explicit parenthesized names exceed limit |
| duplicate_tokens | 14 | 5–1,000 | Minimum length of identical definition bodies |
| cohesion_minimum | 8 | 3–1,000 | Minimum number of named definitions for a grouping observation |
| dependencies | 10 | 1–1,000 | Distinct local references exceed limit |
| public_limit | 40 | 1–1,000 | Named public declarations exceed limit |

Use `exclude = ["Generated/*"]` for relative, case-sensitive shell patterns.
The asterisk can match slashes. Use `ignore = ["CLR001"]` to disable a specific
rule. The report records both settings. Suppression changes the score. Unknown
fields, unknown rules, out-of-range numbers and attempts to enable execution in
configuration are errors.

## Compare reviews and gate changes

```sh
lean-assess . -f json -o before.json
# After a change, use the same paths and policy.
lean-assess . --baseline before.json --fail-on warning --min-score 80 \
  --min-dimension correctness=90 --min-dimension security=85 --bundle after
```

The default `--fail-on never` reports observations without failing on severity.
`error`, `warning` or `info` sets a threshold inclusive of more serious findings.
With a baseline the threshold applies to new findings. Score floors always apply
to the current code and a positive floor fails on an unscored input.

Keep baselines in a protected location outside the change under review. They
must match the schema, mode and policy. Fingerprints include relative path, rule,
declaration, projected local context and occurrence number. They do not depend
on line numbers. Renames, changes to nearby tokens and moving the input root
can produce new fingerprints. Review the scope when files disappear or rename.
A resolved fingerprint means an observation disappeared from a file still in
scope. It cannot establish that the underlying issue was repaired. Added and
missing paths are reported separately. Findings on missing paths count as
`out_of_scope`. Any change to the path set suppresses `score_delta`. The JSON and
SARIF comparison objects include the complete lists. Earlier v1 reports remain
valid baselines. Keep the engine version fixed when measuring changes to code,
since rules and classification can change between releases.

### Possible moves

If a reviewer splits `Invoice.lean` into smaller modules, the same warning
can disappear in one file and appear in another. **Review changes** groups
these tentative matches first. **Open current finding** clears the list
filters and selects the destination. The detail includes its earlier
location. In the editor you can revise that line immediately. Compare a
different file set with the CLI.

A possible move is still new. The previous observation still counts as
resolved at its original path or outside the new scope. A copy, a change
of imports or new surrounding bindings can change behavior even when the
selected code looks identical. The hint makes no claim about Git history.

The matcher removes ordinary retained observations first. It considers
only named declarations and matches the qualified name, declaration kind
and visibility, projected tokens, location among those tokens, rule,
message and evidence source. It preserves string contents, including
spaces. It handles ordinary quoting and moving a declaration between a
namespace block and its qualified spelling. It skips multiple candidates,
file-level issues, anonymous commands and records lacking a `move_key`.
A declaration's optional `prefix_line` locates earlier attributes or
modifiers. The saved JSON viewer and `--baseline` reader check each key
against a matching named program and its line span, including this
prefix. They reject positions inside
recorded embedded proofs. Standalone proof ranges lack columns, so a
shared boundary line can still contain a program. These checks cannot
authenticate the source or recover a missing old file. The live editor
has just the prior score and compact observation records. It cannot
recheck the previous declaration spans. Changes to code or
diagnostics may suppress a hint. Differences in indentation, scope or
outside dependencies can still warrant a closer look.

When upgrading, keep the old report. For the most consistent move hints,
scan the original revision again with the new version and compare the
refactor against that second report. A newer reader can identify more
proof arguments, which changes the tokens it uses to recognize a move.
A missing hint never clears a new finding.

The optional JSON `comparison.possible_moves` array pairs `previous`
(path, line, rule, fingerprint and move key) with `current` (the new
finding fingerprint). This association is separate from the ordinary
path-based identity. SARIF stores it in `runs[0].properties.comparison`
and leaves each result's tracking fingerprint unchanged. The browser
checks the link against the new finding and the recorded earlier scope.
Keep the original baseline for independent verification.

### Reading the policy

Choose **Scoring** to see the six weights, deductions and gate thresholds.
**Active assessment policy** lists source directories, exclusion patterns,
ignored rules and all eight rule settings, including the line length and
decision limit. **Inspect policy** on a filtered result goes directly there.
Patterns show the configuration. They cannot tell you which other files
existed at scan time. Relative paths depend on how the input was selected.

Text and Markdown include rule settings using the TOML keys. SARIF includes
the full `policy` and `gate` under the run properties. Print includes a compact
summary. Very long lists in the viewer show an explicit abbreviation. Open
the JSON for their exact spelling and order. Exclusions must be printable
single-line patterns. Review them for sensitive directory names before
sharing.

## Repository paths

By default the CLI labels files relative to the common input directory. If
the only input is `Parcel/Queue.lean`, the report uses `Queue.lean`. This
keeps one-off reports portable. For a stable baseline, code scanning or a
review of just the changed files, choose `--project-root DIR`. A scan from the
checkout root can use the following commands.

```sh
lean-assess . --project-root . -f json -o base.json
lean-assess Parcel/Queue.lean --project-root . --baseline base.json --fail-on warning -f sarif -o queue.sarif
```

The second command labels the file `Parcel/Queue.lean`. SARIF stores a
percent-encoded URI relative to the checkout. JSON, HTML, Markdown and text
refer to the same project-relative file. Use the checkout as the base for
opening the results. The command does not upload them.

- The root must be an existing directory containing every file and input
  directory. File arguments remain relative to the working directory. From
  inside `Parcel` use `lean-assess Queue.lean --project-root ..`.
- The flag anchors labels, exclusion patterns and fingerprints. It never
  adds sibling files.
  With no paths, the usual scan of the current directory applies. An input
  outside the root, a symlink root or stdin with this flag returns exit 2.
- Use exclusions relative to the same root, such as
  `exclude = ["Parcel/Generated/*"]`. Keep the policy, mode and engine version
  fixed. Only selected modules contribute to import and predicate discovery.
- A partial review can omit dependencies, disagreements between files or
  import cycles. Review the full project for release decisions. A partial
  comparison suppresses the score delta when the path set differs and marks
  missing files as outside the current assessment.

### Source directories

Lean uses a module name such as `Transit.Types` for a file called
`Transit/Types.lean` under a source directory. The directory on disk may
be nested, for example `packages/domain`. Look up the actual source
directories in the Lake configuration of the project. Supply them relative
to the report paths. Anchoring labels with `--project-root .` at the
checkout root makes this straightforward.

```sh
lean-assess apps packages --project-root . --source-root packages/domain --source-root apps/mobile/logic
```

For repeated use put the following line in a policy file before `[weights]`.

```toml
source_roots = ["apps/mobile/logic", "packages/domain"]
```

- With no explicit roots the scanner looks under `.`, `src` and `lib`.
  A nonempty list replaces those defaults. CLI and policy entries combine.
  Use forward slashes and relative paths without `..`. Duplicate paths
  and order have no effect. Root settings are incompatible with stdin.
- A source directory only maps the files already selected. It cannot
  select more files, execute Lake configuration or affect a compiler's
  search path. Use the CLI for nested directories. Browser uploads use
  filenames alone. Trusted Lake mode needs its actual dependencies built.
- Inspect **Review paths** in HTML or the `modules` object in JSON.
  `source_root_hints` lists possible directories for otherwise unmatched
  multi-part imports with a unique path suffix. Check each suggestion
  against the project before adopting it. A separate test package can
  produce a misleading hint. `unmatched_source_roots` lists directories
  with no selected file. `ambiguous_imports` counts distinct import names
  with competing paths. These fields appear only when applicable.
- Only unambiguous matches under active roots supply direct local imports
  and public declarations with recognized predicate or Boolean results. Suggestions
  have no scoring effect. With missing imports a proof can look like
  program data in source mode. The dependency graph includes only files
  with programs. Use the same settings for a baseline, or create a new
  baseline after changing the mapping.

## Files, privacy and limits

- CLI input is UTF-8 with optional BOM. Use a single dash for stdin.
  Source size is limited to 2 MiB per file, 128 MiB and 20,000 files per scan.
  The browser accepts 1–100 files and a JSON request up to 2 MiB,
  including escaping and any prior finding references. Use the CLI for larger inputs.
- Directory scans skip symlinks, version control data, Lake output, common virtual
  environments, node_modules and the tool's own output directory. Explicit
  symlink paths are rejected. Existing files and bundles are never overwritten.
- Each file is limited to 350,000 tokens and 20,000 findings. A complete report
  can have up to 150,000 findings. Split larger reviews by module. A trusted
  compiler call has a 90-second timeout and a 32 MiB response limit.
- Reports can disclose identifiers, file paths, code excerpts and compiler
  diagnostics. Keep them as private as the original project. Literal masking in
  excerpts does not redact all sensitive content.
- The browser app binds only to loopback. It has no external services, analytics
  or persistent source store. Avoid port forwarding. A downloaded HTML file
  allows filtering and inspection offline. Launch the app to assess new code.
