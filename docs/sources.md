# Sources and design decisions

Review date 2026-12-23. A whole-tree inventory recorded paths, sizes and SHA-256
digests. The corpus run read each regular Lean source, recorded rejected input and
compared proof boundaries against upstream examples. Targeted reading covered the
parser, elaborator, declaration forms, coding conventions, diagnostics and mixed
programs. This is a combination of automated analysis and focused human-readable
source review. Counts do not represent a line-by-line manual audit of generated C,
manual assets, external code or proofs.

## Provenance

The [archive and installation check](evidence/source-checks.json)
matched all 17,133 indexed paths to the three archives below. It verified
file contents, link destinations, both installed goal-bill resources and
the Anvil installation. Instructions in source archives were treated as
project material. The user separately invoked the goal-bill skill.

| Material | Revision | Inventory |
| --- | --- | ---: |
| [CSLib 4.38.0-rc2](https://github.com/leanprover/cslib/tree/347b3f4889e0aa5c21dd66865c61232ef60396d8) | Uploaded archive | 461 files, 401 Lean |
| [Lean 4.38.0-rc2](https://github.com/leanprover/lean4/tree/f0762daa887268d43a6198ba4c4eed7f8e3ad59b) | Official archive for the named tag | 16,055 regular files and 11 links, 8,690 regular Lean sources |
| [Reference manual](https://github.com/leanprover/reference-manual/tree/c5de194cbe05c59604de13f63a9845c8fd199091) | Uploaded 2025-03-28 release | 606 files, 158 Lean |
| goal-bill | Uploaded skill and its goal-file reference | 2 text resources |

The attached Lean archive exceeded the transfer tool's 32 MiB limit. The review
used the [upstream tag archive](https://codeload.github.com/leanprover/lean4/zip/refs/tags/v4.38.0-rc2).
Its revision matches the official Lean compiler used in verification. Byte identity
with the inaccessible upload could not be established. The manual targets
`nightly-2025-03-28`. For behavior that changed across versions, the pinned 4.38
implementation and live compiler results take precedence.

### Which files were assessed?

A [second inventory](evidence/materials.json) on 2026-12-24 read each
archive member, checked its CRC and compared each regular file to the
extracted bytes. Across the three archives, 9,249 regular files have
the `.lean` suffix. The corpus contains 9,246 readable sources. The
other three are invalid-text fixtures under `tests/elab_fail`.
Three more `.lean` entries are symlinks. These six entries received
no grades.

The Lean archive also has 2,878 generated C files with distinct module
headers and 1,825 expected test outputs. These files help explain
compiler behavior. Counting generated implementations again would
inflate the apparent coverage. The inventory lists scripts, manual
assets and configuration separately.

### SHA-256 checksums

```text
b413853f03470da9ce0d1b794c1af1397d489dfb7f5de7daf6556d5fc43836ce  cslib-4.38.0-rc2.zip
6895c62905ff5ef7cb00840c80156869fa5bb6fe13e1f1ade33228b079872047  lean4-4.38.0-rc2.zip (upstream)
d9151f26d10f3a1594f2dd463c0a00b5cd8878a06d1ef9411d197e48df733d41  reference-manual-release-2025-03-28.zip
b5730ce85ce05d416a21fbb4df60676ebc4b656ba74c38d40dfe1299a83ebf66  goal-bill.skill
b812fbdacc61221f732a61f451e5a67a334e271a634272d4fca2f537a2e4f84a  lean-4.38.0-rc2-linux.tar.zst
```

## What informed the implementation

- Lean's [process API](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/System/IO.lean#L1663-L1740)
  sends both `IO.Process.run` and `IO.Process.output` through `binOutput`.
  That path can call `spawn` and the
  [native runtime](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/runtime/uv/process.cpp#L254).
  Review the selected executable and the origin of the arguments when
  [SEC004](rules.md#sec004--process-execution-boundary) appears. The
  presence of the call alone does not establish that misuse occurred.
- Lean's [panic implementation](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/runtime/object.cpp#L201-L215)
  includes a path that reports a panic and returns a default value.
  A reviewer seeing [COR002](rules.md#cor002--panic-or-unreachable-path)
  should check how the program handles that input. The finding alone
  cannot predict the exit status.

- Lean's [structure parser](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Command.lean#L283-L317)
  distinguishes a named constructor from its fields. The
  [term grammar](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Term.lean#L470-L490)
  uses commas for brace literals. [Result sort inference](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/MutualInductive.lean)
  checks the constructor fields. The trusted bridge uses
  [declaration ranges](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/DeclarationRange.lean)
  to associate the elaborated result sort with the type's own name.

- The manual's [definitions](https://github.com/leanprover/reference-manual/blob/c5de194cbe05c59604de13f63a9845c8fd199091/Manual/Defs.lean#L564-L609)
  distinguish declaration forms. Its [elaboration chapter](https://github.com/leanprover/reference-manual/blob/c5de194cbe05c59604de13f63a9845c8fd199091/Manual/Elaboration.lean#L105-L115)
  helps explain why syntax alone cannot recover every role.
- Lean's [module parser](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Module.lean)
  and [frontend](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Frontend.lean)
  describe header processing and how elaboration changes the environment.
  The default scanner works without importing dependencies. The opt-in bridge uses
  the real frontend and retains the distinction in every report.
- [MutualDef.lean](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/MutualDef.lean#L1240)
  attaches a proof flag to declaration information. Checking the final type also
  catches inferred proofs. [Info trees](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/InfoTree/Types.lean)
  expose expected term types, binder status and goals. [Structured messages](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Message.lean)
  preserve individual unsolved goals. Looking at the expected slot avoids
  concealing an error when a proof is supplied where data is required.
- Lean's [standard library conventions](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/doc/std/style.md)
  motivated checks for spacing, separators and width. [CSLib's guidance](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/CODESTYLE.md)
  and the [Lean community style guide](https://leanprover-community.github.io/contribute/style.html)
  motivated the configurable policy and low-severity treatment of documentation.
- The [CSLib relation algebra classes](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Foundations/RelationAlgebra/AtomStructure.lean)
  and their [group instances](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Foundations/RelationAlgebra/Group.lean)
  exposed the need for an in-scope predicate index across files. Lean's map
  implementations exposed proof instances of LawfulSingleton. The release-time
  [extractor](../tools/ExportPredicates.lean) records only public predicate names
  from the pinned toolchain. It exports no implementations, statements or proofs.
- Lean's [name resolution](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/ResolveName.lean#L157-L244)
  and [open syntax](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Command.lean#L817-L862)
  informed namespace, selection, hiding and renaming checks. The pinned
  [keyword export](../tools/ExportKeywords.lean) distinguishes 140 bare syntax
  tokens from references to similarly spelled quoted declarations.
- [RecursorOracle.lean](../tools/RecursorOracle.lean) records the argument
  order and branch parameters of 1,214 recursors for 405 data types in
  Init. It checks that the input being examined must be data. It records
  where each branch returns the type specified by the motive.
- [InputOracle.lean](../tools/InputOracle.lean) records visibility,
  argument names and roles for 2,648 signatures and result type names
  for 1,329 projections in Init and Std. The signatures cover 1,290
  calls with proof inputs, 1,144 Init calls with scalar inputs and
  68 further Init calls with an input of the generic result type.
  Lean's universe levels guarantee data inputs for these 68 calls.
  The other 146 signatures cover collections. The table identifies
  1,331 positions in 876 signatures where a constructor has known
  field types. For example, the index to `List.get` has type `Fin`.
  Across the table, 92 signatures include defaults (152 positions in
  total) and 647 return the receiver type. This helps
  distinguish a completed array update from a function awaiting a bound
  and locate a missing number in `Fin (Nat.add 1 sorry)`. The table also records which modules supply
  42,589 public names, including 3,666 qualified type names.
  The index covers 4,729 public import links across 1,982 relevant
  modules and 61 conventional accessor names.
  [PublicNames.lean](../tools/PublicNames.lean)
  lists 1,927 root identifiers and aliases in Init and 3,666 qualified
  type names from the installed libraries. This lets the scanner tell
  some library names from automatically introduced arguments. The
  [input experiment](function-inputs.md#how-often-does-source-review-identify-the-proof-inputs)
  compares the result with independently recorded compiler types.
- The [SARIF 2.1.0 specification](https://docs.oasis-open.org/sarif/sarif/v2.1.0/os/sarif-v2.1.0-os.html)
  and [published JSON Schema](https://json.schemastore.org/sarif-2.1.0.json)
  inform the interchange format and the Unicode column choice.

### Program boundaries in Verso

Verso 95df61b4 uses the same Lean toolchain as this project.
The [command and term grammar](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/src/verso/Verso/Doc/Concrete.lean#L285-L359)
distinguishes named documents from fenced terms. The
[terminal term](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/src/verso/Verso/Doc/Concrete.lean#L437)
and [terminal command](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/src/verso/Verso/Doc/Concrete.lean#L680)
informed the scanner's end-of-file rule. See [document scope](documents.md)
for examples and limitations. The source scanner has no Verso dependency.

## Adjacent tools

| Source | Relevant strength | Product decision |
| --- | --- | --- |
| [Lean linters](https://github.com/leanprover/lean4/tree/v4.38.0-rc2/src/Lean/Linter) and Lake | Native type and build evidence | Mark compiler evidence separately and make execution a CLI opt-in |
| [lean-fmt](https://github.com/jcreinhold/lean-fmt) | Formatting, editor and CI use | Report actionable spacing issues without modifying source |
| [lean-cyclo](https://github.com/alok/lean-cyclo) | Branch complexity | Make the precise decision-token count inspectable |
| [lean-metrics](https://github.com/AxiomMath/lean-metrics) | Built-project structure | Provide an offline, explicitly limited local-reference graph |
| [Jixia](https://github.com/frenzymath/jixia) | Semantic analysis | Validate source decisions against compiler metadata |
| [cLEANsheet](https://github.com/ANRGUSC/cLEANsheet) | Reproducible repository and axiom audits | Preserve evidence and exclude proof grading |
| [lean-census](https://github.com/project-numina/lean-census) | Compare declaration distributions in pinned libraries | Record sample scope and distinguish program declarations from proof statistics |
| [Quality indicators for Lean libraries](https://github.com/RemyDegenne/lean-quality-indicators) | Ask focused review questions of sampled declarations | Attach a concrete question or repair to a reproducible finding |

The differentiating claim is limited to the reviewed combination of local source
assessment, optional compiler evidence, proof-aware comparisons, six programming
scores and a portable review workbench. These references do not establish market
share, absolute accuracy or superiority over every alternative. No external
project source archive is packaged with the application.

## How to interpret the measurements

We consulted these preprints on 2026-12-24. They inform the
[review decisions](guide.md#how-to-use-a-score-of-91). None of the
studies evaluated this instrument or validated its weights.

- [Lean Census](https://arxiv.org/abs/2611.28430v1), sections 6 and 8,
  compares Lean libraries and shows that even different areas of
  Mathlib have different distributions. Whether such statistics track
  maintainers’ judgments remains open. Check a module against its own
  purpose and review history.
- [Beyond Functional Correctness](https://arxiv.org/abs/2610.19167v1),
  pages 1 and 16, studied 65,663 Python programs from 73 models.
  Static measurements exposed differences beyond benchmark pass rates.
  The authors discuss missed issues, false positives and the limits of
  applying the results outside Python. We show static observations and
  compiler evidence separately.
- [On the Reliability of Code Comprehension Proxies](https://arxiv.org/abs/2605.23008v2),
  pages 1 and 8, compared expert rankings and student tasks on eight
  Java snippets. The question asked changed how well the measure
  tracked the rankings. A missing docstring or a large parameter list
  is a reason to inspect the code. The clarity score cannot measure
  what a particular Lean programmer understands.

## How a named input changes the remaining arguments

The [credit example](programs.md#which-value-does-the-caller-still-owe)
has two calls with different jobs for the last input. To check how the
reader distinguishes these cases, start in a trusted checkout of this
repository with Lean 4.38.0-rc2 and Python 3.11 or later.

```sh
python3 -m tools.domain_study emit | lean --json --stdin | python3 -m tools.domain_study check
```

The [study](../tools/domain_study.py) emits a fixed collection of small
Lean definitions. The middle command runs Lean on this generated file.
The last command reads the compiler's replies and runs the source reader.
It rejects compiler errors, missing or repeated replies, and results from
a different set of examples. Use only the supplied examples in a trusted
checkout. A normal source scan never runs this command.

Each case starts with `(n : Nat) (k : Nat := n)` and ends with
`(fixed : …) (proof : True)`. For the third input, Lean inspects the
elaborated domain directly using `Expr.hasLooseBVar 1`. Here index zero
is `k` and index one is `n`. If the domain contains `n`, supplying
`fixed` by name can determine `n` as well. The reader must then leave
only `proof`. Otherwise it must leave `n` and `proof`.

Lean found this dependency in 878 of 1,534 distinct expressions. The
reader returned the expected input list in all 1,534 cases. These
examples cover grouping, arithmetic, written types, local functions
and project helpers. They test which positions remain. They do not
establish that a caller can construct every proposed argument or that
arbitrary syntax extensions have the same behavior.

### Named arguments and local functions

To try the same check with named values, nested conditions, aliases
and local functions, select the second collection at both ends.

```sh
python3 -m tools.domain_study emit --calls | lean --json --stdin | python3 -m tools.domain_study check --calls
```

Lean found the dependency in 1,961 of the 3,792 expressions. The reader
agreed in all 3,792 cases. Each collection has distinct cases within it.
The two collections have 36 expressions in common. These are regression
tests for the distinctions used to build the reader. Use a separate
sample to estimate performance on your own project.

The source reader uses parameter names and positions from 1,935 entries
in the pinned Lean `Init` environment. A second table describes 336
signatures where input and result types share information. For example,
the elements of a list and the fallback to `List.headD` must have the
same type. An explicit type argument can fix that type before the
reader sees a value. Both tables come from Lean's elaborated types.
Regenerate them in the same trusted checkout.

```sh
lean --run tools/ExportTypeInputs.lean | diff -u lean_assess/init-types.txt -
lean --run tools/ExportTypeInputs.lean layouts | diff -u lean_assess/init-layouts.txt -
```

Empty diffs mean that the compiler emitted the packaged data. Scans
read the local files without launching Lean. A project can introduce
its own definitions and aliases. An unresolved overload, a different
release or a helper defined outside the available modules can change
which type Lean infers.

### Numeric types and argument order

An inferred number can take its type from another argument. Writing
`(7 : Nat)` fixes that type immediately. This difference can change the
inputs left after saving a function. Check the reader against Lean with
identity functions, arithmetic, aliases and reordered named arguments.

```sh
python3 -m tools.domain_study emit --numbers | lean --json --stdin | python3 -m tools.domain_study check --numbers
```

Of the 3,532 expressions, Lean found a dependency in 2,795. The reader
agreed in all 3,532. Counting each expression once across all three
collections gives 8,819 distinct comparisons. These examples were used
to improve the reader. They measure regressions on the supported forms.
For an example of how an inferred type affects an assessment, see
[the two fields of an invoice](programs.md#which-field-of-a-pair-is-missing).

### Grouped parameters, powers and delayed expressions

The [fare example](programs.md#which-part-of-a-power-determines-the-price)
depends on how Lean handles the exponent. Compare it to a base with an
explicit type. Other cases vary the order of named and positional
arguments, type placeholders in groups such as `(x y : _)`, and when
Lean knows the type of a result in a branch.

```sh
python3 -m tools.domain_study emit --inference | lean --json --stdin | python3 -m tools.domain_study check --inference
```

Lean found 1,884 dependencies in 3,728 expressions. All 3,728 predictions
matched. Across the four studies there are 12,538 distinct expressions.
These are regression cases on the pinned compiler. Custom notation,
type classes and macros can affect elaboration outside this sample.
For code you trust, use `--trusted-lean` to check the actual declarations.

### Local patterns and comparisons

In `fun x => x + 1 = (8 : Nat)`, Lean processes the arithmetic and
comparison together. The written `Nat` can determine the type of `x`.
In `fun x => Eq (x + 1) (8 : Nat)`, Lean elaborates the addition before
the second argument to `Eq`. This can leave the input type open until a
call supplies `x`. In a [saved call](programs.md#can-a-type-annotation-change-the-missing-input)
that difference can determine whether a price is still needed.

The source reader tracks signatures up to 512 tokens, with at most 256
in any parameter group or in the result type. For larger signatures it
may leave an argument's role unresolved. When a call uses `id`, a
local definition or parameter with that name takes precedence over the
built-in identity function.

The [fifth study](../tools/branch_cases.py) varies the order of the
operands, local type annotations, `match` patterns, field and collection
access and `do` blocks. Run it from a trusted checkout with Lean 4.38.0-rc2.

```sh
python3 -m tools.domain_study emit --branches | lean --json --stdin | python3 -m tools.domain_study check --branches
```

Lean recorded 4,375 dependencies in 8,972 expressions. The source reader
agreed on all 8,972. Across all five studies there are 21,500 distinct
expressions. The checker verifies one digest and a complete set of
compiler answers before reading groups of 1,500 declarations. It keeps
the original case numbers so you can locate a disagreement in the
generated file. These are regression tests for specific Lean constructs.
They do not measure accuracy on arbitrary programs.

### Values and proofs in arguments

When you read `(Eq.refl Nat).mp (subtotal + fee)`, the equality lets
Lean transport a value from one type to another. The result is still
a number. A missing `fee` belongs in the report. In a pattern such as
`.mk (snd := n) (fst := h)` against `PProd True Nat`, `n` is the amount
and `h` is the proof. Exchanging the written order keeps those roles.

The [paired examples](../tests/test_result_paths.py) exercise these
distinctions through branches, lookups and calls. A local parameter
named `id` can be an ordinary callback. A function that takes a numeric
argument can also reveal the type of an earlier `let` binding when
the initializer alone gives no answer.

In `(fee : Nat := id (a := 3) + sorry)`, the second assignment supplies
a named argument. The addition still belongs to the default value.
Likewise, a function can set a `Fin` bound or a `Vector` length using
both a number and a proof. The [default and index tests](../tests/test_default_boundaries.py)
check that repairing the number clears the error and editing the
approval alone leaves the score unchanged.

## Editor reference data

The [reference comparison](../tools/reference_study.py) uses the matching
Lean release's existing editor indexes. See
[the version 6 Ilean record](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/Lean/Server/References.lean#L205-L219)
and [the JSON encoding](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/Lean/Data/Lsp/Internal.lean#L272-L299).
To reproduce the comparison from the project checkout, use an unpacked
Linux distribution and the corresponding Lean source checkout.

```sh
python3 -m tools.reference_study --toolchain /path/to/lean-4.38.0-rc2-linux --source /path/to/lean4/src
```

The check reads the indexes and byte-matches the sources without compiling
them. It compares distinct directed pairs within one file. The sender must
be a `def`, `abbrev` or `opaque`. Both endpoints must have a unique program
row and a matching definition position in the index. An indexed use must
also have the correct enclosing declaration, occur inside its lines and
avoid recorded embedded proof spans. Editor columns count UTF-16 code units.
The comparison converts them to one-based Unicode scalar positions first.

`matched / indexed` measures how much of this reference set appears in
the report. `matched / reported` measures how often an eligible reported
pair appears in this index. Neither ratio establishes the correctness of
an individual link. Generated helpers and missing parent names can prevent
an editor match. Inferred receivers and notation can hide a source use.
The study assigns paths deterministically by the first six hexadecimal
digits of SHA-256. A remainder of zero modulo five selects the validation
group. The remaining files supply examples for diagnosis.

### Scoped scalar notation

On 2026-12-24 the CSLib learning examples exposed a source ambiguity in
`error`, `optimalError`, `hypothesisError`, `falsePositiveError`,
`falseNegativeError` and `empiricalError`. Each result is a nonnegative
extended real. Mathlib defines
[`ℝ≥0`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Basic/NNReal/Defs.lean),
[`ℝ≥0∞`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Basic/ENNReal/Basic.lean)
and [`ℚ≥0`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Data/NNRat/Defs.lean)
as scoped notation. Source review treats each contiguous spelling as a type
when its corresponding scope is active. `ℝ ≥ 0` remains a comparison when
`ℝ` is a variable. The original positions remain intact. The regression
suite uses local Lean notation with the same tokens and checks the
imported-scope case independently, without loading Mathlib.

## CSLib program boundaries

A Lean `example` can request data. For example, an inductive derivation
tree in `Type` can store a complete construction. The same `⇓` notation
can also denote a proposition. The assessment uses evidence about the
expected result, including imported notation and the visible instance.

### Reproduce the classification study

Use the repository root and the extracted [CSLib 4.38.0-rc2 release](https://github.com/leanprover/cslib/tree/347b3f4889e0aa5c21dd66865c61232ef60396d8).
Set `CSLIB_SOURCE` to the directory containing `Cslib.lean` and `CslibTests`.

```sh
python3 -m tools.example_study "$CSLIB_SOURCE"
python3 -m tools.export_cslib "$CSLIB_SOURCE" | cmp - lean_assess/cslib-scope.txt
```

The first command verifies the 401-file input manifest and checks the
public report, once per file and once for the complete project. It exits
unsuccessfully for a missing program, an unexpected example, a duplicate,
or a proof without an exclusion range. The second independently rebuilds
the interface and compares every byte. Neither command runs Lean code.
The GitHub build verifies the archive hash above and runs both checks.

Two examples illustrate why the return types in this interface matter.
Both `Trajectory` and `ConcreteExecution` project six optional values
and one set of messages through [the transition operations](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Computability/Distributed/Consistency/Transition.lean#L57-L95).
An operation on the result of `snd` therefore needs a set receiver.
Elsewhere [filling a sequent context](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Logics/LinearLogic/CLL/Basic.lean#L169-L181)
uses `::ₘ` for multiset insertion. Treating this as list construction
would give later calls a false method link.
An outdated interface can hide an unfinished program argument even when
all public names still match. For example, `ConcreteExecution.history`
expects an execution followed by evidence that it is well formed. The
packaged interface must keep those two positions distinct.

The package also records default information on 143 explicit inputs
in the 52 signatures with proof arguments. Six of those inputs have
defaults. An alias such as `let init := Cslib.WordRAM.Data.init
(w := 8) (r := 2) (input := [])` needs only the length proof.
Leaving out `(input := [])` means the next call must also provide
the actual words. The [WordRAM definitions](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Computability/Machines/WordRAM/Defs.lean#L139-L150)
show both initialization signatures.

The index also retains argument order for 411 functions with a known
result type. Across both groups, 463 signatures have 842 explicit inputs
and seven defaults. A method on a pair and a method on its first field
can expect different arguments. The [list split](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Algorithms/Lean/Query/Sort/Merge/Defs.lean#L34-L35)
returns two lists. The index keeps both component types here and in
five other concrete pairs. A type parameter alone cannot identify a
specific method. A product inside an equivalence or embedding does
not make the outer result a pair. See the [worked bill](record-inputs.md#which-charge-is-missing-from-a-split-bill)
for a local example.

Three longer signatures now carry proof positions, including the two
`IsMLL.rec` functions. In `RelationAlgebra.ofTarski` the superscript
`ᶜ` is a postfix operator and `star` is an
[imported operation](https://github.com/leanprover-community/mathlib4/blob/v4.38.0-rc2/Mathlib/Algebra/Notation/Defs.lean#L88-L92).
Counting either as a parameter would shift the arguments of an explicit
`@` call. The reader records the export for this import and compares
every unquoted identifier character with Lean's
[lexer predicates](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/Init/Meta/Defs.lean#L101-L134)
in the [identifier check](../tests/test_identifier_letters.py).

A separate reviewer labeled the target sort of every `example` in the
archive before seeing the assessor's results. The [published labels](../tools/cslib_examples.json)
are paths and line numbers. Of 546 occurrences, 38 are in comments, 449
request proofs and 59 request program values. Seven of the 508 commands
are in expected-error guards. Classification says what the target asks
for, regardless of whether the body compiles. The labels helped refine
the reader, so agreement on this release is a regression check. It cannot
predict accuracy on a new library.

### What the package reads

[The generator](../tools/export_cslib.py) reads just the 351 library
modules. Its output records 6,636 public names and signatures and 86
notation forms, with module dependencies and content digests. No example
labels, test files, implementations or proofs are needed at runtime.

A child record can refer to an inherited field. For example,
[the deterministic machine](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean#L55-L69)
uses `toMultiTapeNTM.IsDeterministic`. The inherited receiver selects
a predicate returning `Prop`. Its `deterministic` field holds evidence.
The transition relation `Tr` remains part of the program.

The reader follows the selected sources first. A missing import can use
the pinned public interface. Ambiguous local paths block that fallback.
An incomplete project or a library from another release can have different
types. For the strongest evidence, check a trusted build with the exact
dependencies it uses.

The recognition of type-dependent syntax relies on specific release
contracts. For example, compare [the inference system's result sort](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Foundations/Logic/InferenceSystem/Defs.lean),
[modal satisfaction](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Logics/Modal/Semantics.lean)
and [linear-logic derivation trees](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/Cslib/Logics/LinearLogic/CLL/Basic.lean).
For supported transition attributes, the reader recognizes the declared
relation and generated names without executing the extension. Replacing
a provider or introducing a competing instance can leave a result
unresolved. See [Programs](programs.md#when-imports-change-the-answer)
for a way to check a disputed result.
