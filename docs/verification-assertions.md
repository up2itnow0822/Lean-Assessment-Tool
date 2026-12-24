# v1.13 · Executable checks in Lean programs

A function can have the expected type and return the wrong answer.
In [review 16](reviews.md), changing two functions broke 21 executable
checks. The previous assessment missed all 21. This release reports each
failure at the `#guard` that Lean rejected. [The guide](assertions.md)
explains how to read a failed check and how to retest one that Lean
could not confirm.

## Answer key and regression gate

We calculated expected answers in Python before running Lean 4.38.0-rc2.
The [exercise generator](../tools/assertion_study.py) covers the latest
reading, threshold crossings, list prefixes, pairing, swapping and a
bounded value. Each version has 131 executable checks, six program
units, 14 program lines, one theorem and one embedded proof. The
[results and input digests](evidence/v1.13-assertions.json) cover all
655 answers. Direct Lean agreed on every outcome.

| Change | Lean failures | New | Retained | Resolved | Trusted score | Error gate exit |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original program | 0 | — | — | — | 100 | 0 |
| Edit proofs alone | 0 | 0 | 0 | 0 | 100 | 0 |
| Use the first reading and an inclusive threshold | 21 | 21 | 0 | 0 | 69 | 1 |
| Edit proofs with both bugs present | 21 | 0 | 21 | 0 | 69 | 0 |
| Repair both functions | 0 | 0 | 0 | 21 | 100 | 0 |

The first two changes used the original as their baseline. Each later
change used the preceding broken revision. All 21 errors kept their
fingerprints across the proof edit. The comparison gate in that row
passed because none of the errors were new. The errors still counted
toward correctness. Source review counted 131 checks in each revision
and reported that they had not run. Its score stayed at 100 throughout.

To repeat the comparison locally, use the repository root, an installed
`lean-assess` and the pinned compiler. The generated programs are
controlled inputs. Trusted mode can run arbitrary code.

```sh
python3 -m tools.assertion_study regression --answers
python3 -m unittest -v tests.test_readings tests.test_assertions
```

The [assertion tests](../tests/test_assertions.py) include declarations
beside checks, checks without declarations and intentionally consumed
diagnostics. In 14 separate CLI examples, the trusted assessment reported
11 failed checks. Multiple diagnostics from one operand resulted in one
finding. The scanner excluded proof errors, preserved adjacent declarations
and kept private expression markers out of the five report formats.

A separate exercise used 21 names, including Unicode and identifiers
beginning with underscores. All 113 checks failed in each of two versions
with different data. All 226 locations agreed with Lean. The second
version replaced 113 old errors with 113 new ones. A third version
resolved all 113.

## Which checks actually ran

A local recursive function can leave a placeholder unresolved when
Lean evaluates an assertion. In the test case, `#eval` returned `false`
while `#guard` produced no error. Moving the helper to a separate
definition exposed the failed check. Correcting the expected value
cleared it. The assessor records an unconfirmed check separately from
a reported failure. It does not penalize the unresolved check or assert
that a silent command passed.

The [compiler and browser records](evidence/v1.13-recursion.json) include
13 identifiers across 17 kinds of binder, 39 failing checks and 13
checks with unresolved local recursion. Fourteen installed reviews
produced 70 reports. Across 36 offline views we checked 76 visible
locations, verified the priority of real findings and compared 18
re-exported files byte for byte.

## Where a proof ends

A local group can bind data functions and proofs in either order.
We compared source-only review with an empty executable search path
and trusted review with the pinned compiler. Lean also processed the
original CRLF files directly. The two modes can have different advice
when only the compiler can establish that a parameter is unused.

| Workload | Expected program placeholders | Located in each mode | Findings retained after renaming proofs |
| --- | ---: | ---: | ---: |
| 18 callback forms in both declaration orders | 36 | 36 | 55 |
| Inline and multiline recursive declarations | 94 | 94 | 95 |
| Callbacks outside a branch or statement | 42 | 42 | 48 |
| Overlapping scopes inside a function | 35 | 35 | 38 |
| Equations, tactics and semicolons | 45 | 45 | 46 |

The last column counts all rules. Each rename kept all six scores
and produced no new or resolved findings. Removing only the program
placeholders from the 94 layout cases and 45 tactic cases left zero
`COR001` errors. In the latter group, both inputs to each function
were unused outside proofs. Trusted review located all 90 unused
inputs at their binders.

The [helper](evidence/v1.13-helpers.json) and
[branch](evidence/v1.13-branches.json) records include the expected
counts, file digests, exits and report checks. A separate comparison
retained ten failed assertions through a proof edit, then replaced
four of them after a data edit. [Local scope](../tests/test_recursive_scope.py)
and [branch tests](../tests/test_recursive_branches.py) preserve small
examples. This evidence covers the tested syntax. A bounded lexical
scan cannot resolve every binding, custom macro or incomplete program.

## Callback arguments and control flow

The [callback study](evidence/v1.13-callbacks.json) records each run in
both modes. Every generated file was also accepted directly by Lean.
We marked program and proof slots before filling them with identical
`sorry` terms. A passing result requires an exact match for declaration,
line and column in JSON and both coordinates in SARIF. A count alone
would miss a proof error that happened to replace a program error.

| Test input | Functions in one version | Program holes per mode | All findings retained on proof edit |
| --- | ---: | ---: | ---: |
| Callbacks in ordinary statements | 49 | 48 | 51 |
| Tactic alternatives | 22 | 22 | 22 |
| All 30 signatures with one to four `Nat` or `True` arguments | 210 | 343 | 356 |
| 45 contexts for 14 shorter signatures | 630 | 782 | 862 |
| Proof terms in piped calls | 315 | 594 | 658 |
| Callbacks in local helpers and equation bodies | 655 | 1,581 | 1,698 |
| 15 actions in 20 statement contexts | 300 | 540 | 961 |
| Pipelines in inferred and typed bindings | 420 | 830 | 1,019 |
| A local function reusing a parameter name | 300 | 750 | 872 source, 882 trusted |
| Partially applied functions in parentheses | 168 | 192 | 194 |
| Sequences starting on the same line as `do` | 528 | 616 | 873 |
| Trailing `where` helpers | 468 | 606 | 994 source, 1,064 trusted |
| Multiline calls in pure expressions inside `do` | 325 | 495 | 602 source, 608 trusted |
| Calling a helper after a local binding | 630 | 564 | 1,105 source, 1,233 trusted |
| Action sequences and fallback paths | 960 | 1,200 | 1,708 source, 1,732 trusted |
| Pattern fallbacks after lambdas, nested actions and branches | 504 | 987 | 1,167 source, 1,169 trusted |
| Semicolons introducing pure terms inside actions | 128 | 192 | 242 |
| One data and one proof argument, with overloaded names | 450 | 450 | 899 |
| Tactic names used as ordinary inputs | 126 | 126 | 128 |
| Actions after a nested initializer | 96 | 128 | 130 |
| Wrapped operations inside initializers | 484 | 484 | 892 |
| Fresh terms followed by checks and return values | 304 | 304 | 306 source, 314 trusted |
| Jumps with compiler warnings consumed | 210 | 553 | 597 |

The studies can overlap. Lean identifies unused inputs and issued 24
warnings about unreachable code in the action sequences. The final seventeen
rows cover 9,017 program locations.
Repairing just those values left zero program placeholders in both
modes. The report can still contain advice about other issues.
Replacing a placeholder can reveal unused inputs for the first time.

The [first generator](../tools/callback_study.py) varies arguments,
grouping, tactic bodies, branch conditions and patterns. In two named
variants, 78 signature excerpts included the name of a public parameter.
The supplied proof reference stayed out of the program error excerpts.
Renaming that parameter in this study retained all 862 findings. A public
parameter name can be used in named calls and is part of the interface.

The [second generator](../tools/callback_boundaries.py) exercises
statement boundaries, piped proofs and local names. Eight ambiguous
combinations were omitted from a separate 315-function study. Lean
rejected five layouts before the 655-function helper study. We revised
the generator for 18 calls whose pipe operands needed parentheses
and 16 loop cases where a repair had to produce `Unit`. We replaced an
invalid nested `let` continuation with a well-formed nested match in
16 cases. All 6,401 callback examples in the final generator ran without
exclusions. For the 450 overloaded calls, each version also includes
901 declarations that establish types and predicates.

Lean's [action grammar](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Do.lean#L25-L39)
explains the distinction between a nested expression and a sequence
of statements. Earlier source checks in development charged 240 proof
arguments in pure expressions and 234 in calls to a trailing helper.
We used [separate action and expression cases](../tools/callback_sequences.py)
to test both failure modes. The action cases include `let some x := … | …`
and its monadic variant with `←`. The fallback starts a new action.
An alternative in a pure pattern match still takes a term.

Review of the following candidate found two more cases. An initializer
such as `xs.map fun n => n+1` could lose its enclosing pattern fallback.
In a pure `let`, the first semicolon could be treated as the end of a
statement. In the final two rows the earlier scanner charged 357 and
80 extra proof arguments respectively. Each remained after the program
repairs. The revised scanner keeps the fallback until the initializer
ends and tracks nested terms before interpreting the semicolon.

The [name and continuation groups](../tools/callback_families.py) exposed three
patterns in an intermediate revision. The type study used 225 pairs of
declarations. We tested both orders, changing which name came through
an open namespace. Source mode initially charged 412 proof inputs.
In the next group it misread 90 ordinary arguments with names such as
`first` as parts of tactics. In the last group it missed 48 program
values when a multiline `let` ended before a semicolon. The final
source and trusted scans located all 704 program holes. As a control,
we kept the proof placeholders and supplied just the missing program
arguments. All three groups then passed the error gate.

An independent review showed how an infix operator can change the
meaning of a line break. In the [wrapping study](../tools/callback_wrapping.py)
we selected 121 layouts accepted by Lean. Of 138 initial attempts, 17
had a syntax or type error. For each accepted layout we changed the
order of the arguments and used ordinary and piped calls. The previous
candidate found all 484 unfinished program values but also marked
210 proof inputs. Supplying every missing program value left those
same 210 false errors. This release found just the program inputs
and reported no unfinished values after repair.

To check the opposite case, we collected the indexed term parsers
from [Lean’s standard grammar](../tools/TermSymbols.lean). It had
165 leading and 89 trailing tokens, with five in both groups. We
verified the scanner’s decision after a number and a line break for
all 249 distinct spellings. That comparison alone cannot predict
the parse of a whole program or any custom grammar.

The [continuation tests](../tests/test_term_boundaries.py) use 38
terms with four forms of callback invocation and two subsequent
actions. We parenthesized one `by exact x` so that the following
semicolon would end the term. The earlier scanner missed 52 program
values. In all three revisions of the test, Lean reported eight
unreachable actions. They follow a nested `Id.run do return x`.
The compiler skips the body of each of these actions, so their proof
arguments depend on the explicit types and the source scanner in
both modes. We checked all eight warning positions in trusted review.

A second input used early returns in nested, braced and ordinary
action sequences. Both modes reported 19 unfinished values,
including one in a live branch where the same name had a new type.
The seven compiler warnings stayed visible. Lean’s
[elaborator](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Do/Basic.lean#L1018-L1023)
issues a different warning for actions it still elaborates.

The [suppressed diagnostics tests](../tests/test_suppressed_diagnostics.py)
use `#guard_msgs (drop warning) in`. Lean accepts these commands
silently. A previous candidate relied on the text of a warning,
so suppressing it made a proof placeholder count as an error. Across
the 210 functions, it reported 847 errors at 553 program locations and
294 proof locations. All 294 false positives disappeared. The
bridge now identifies [jumps](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/BuiltinDo/Jump.lean#L19-L41)
in the elaboration records and checks whether Lean reached the next
action in the parsed sequence. This also distinguishes a macro that
always returns from those that can continue. The new cases use all
30 signatures in seven layouts, including two branches that both
return but leave a continuation for Lean to elaborate. Neither mode
reported a consumed warning. The proof edit retained all 597 findings.
After repair the program error gate passed. Other issues, including
unused inputs, remained.

```sh
python3 -m tools.callback_study proof-tactic --answers
python3 -m tools.callback_boundaries pipelines both --answers
python3 -m tools.callback_boundaries trailing proof-tactic --answers
python3 -m unittest -v tests.test_callback_terms tests.test_callback_boundaries tests.test_helper_scopes tests.test_sequences tests.test_call_conventions tests.test_callback_families tests.test_callback_wrapping tests.test_term_boundaries tests.test_suppressed_diagnostics
```

Remove `--answers` to print the Lean source. The generators require no
compiler. The tests that run Lean require the pinned toolchain.

## Independent review

The [review records](evidence/v1.13-reviews.json) identify the checked
source archive. The independent code and security reviewers both found
the consumed-warning issue. Both reviewed the fix at the same source
revision. All 57 packaged files matched the source and the wheel.

- The code reviewer located all 147 program holes in an independent
  callback exercise. In a separate branch example, changing proofs
  retained 14 findings and resolving the program holes cleared all 14.
  Four unused input warnings appeared only once the body was complete.
- The security reviewer replayed the two original inputs. They retained
  three and twelve missing values respectively in both modes. The
  reported `#guard` failure and three visible compiler warnings stayed
  in the trusted comparison. All 40 files in the eight exported bundles
  omitted the designated proof names and private assertion markers.

These checks cover the tested excerpts. They cannot guarantee redaction
of arbitrary source, identifiers or compiler messages.

At the reviewed revision we cloned a self-contained Git bundle into
a fresh directory. The clone contained 131 commits and 242 tracked
files. Git’s integrity check passed. Using the commit time as
`SOURCE_DATE_EPOCH`, we rebuilt the wheel offline. It was byte-for-byte
identical to the one assessed here. The clone also passed a clean
installation, report generation and a two-module Lake build.

## Projects, saved reports and limits

We built a two-module Lake project four times. The driver uses CRLF
and 15 price checks plus an intentionally consumed error. The assessor
found the same three program units, one theorem and one local dependency
each time. Nine new failures matched `lake env lean --json`, remained
after a proof edit and cleared after repair. Only the regression failed
the comparison gate.

The [application results](evidence/v1.13-application.json) include 51
bundles and 255 reports. Each bundle has text, Markdown, JSON, HTML
and SARIF. We verified 95 finding locations including 71 assertion errors.
A draft counted 96. The one removed warning was in the textbook’s
`Expect.incompleteSuffix`. Its five bit masks had raised the decision
count from eight to thirteen, crossing the limit of twelve. The other
95 locations stayed unchanged across the 51 bundles.

Across 24 offline browser views we checked 212 detail entries. A separate
set of 18 reports spanning v1.0 through v1.12 opened at 320 and 1,366
pixels. Each of the 36 downloads reproduced the original bytes. The
largest report covered 2,701 files. The browser harness loaded the
standalone files into clean, offline documents. It recorded no page
errors or network requests.

The source limit tests accepted 174,997 checks within the token budget
and 174,762 within the two MiB file limit. The first excess token or byte
was rejected. A separate trusted file with a byte order mark, CRLF and
2,048 checks produced 121 matching error locations. The assessor strips
the leading mark and normalizes line endings before invoking Lean.

## Source collection and official library

The [scope evidence](evidence/v1.13-scope.json) separates three studies.

1. Using the [parser oracle](../tools/GuardOracle.lean) with only Init,
   we selected 2,036 files containing the text `#guard`. Of the 1,696
   files accepted by that grammar, 135 had a total of 1,881 checks.
   Every location agreed. The remaining 340 files had parser errors
   and contribute no agreement claim. Five selected upstream files
   supplied a second comparison. Counting lines containing a string
   would give a different answer.
2. We scanned 9,391 files one at a time, including the three source
   trees and the Functional Programming in Lean examples. Of these,
   136 files contained 1,682 recognized checks. Aside from the added
   check counts, 114 files changed relative to v1.12. In Lean's
   `rawTermTacHole.lean`, line 93 is an executable `#eval` after a
   proof. It now receives the execution warning it previously missed.
   Seven line-length findings disappeared after excluding proof text.
   Fifteen complexity warnings also disappeared. Seventy-three findings
   changed fingerprints at otherwise identical locations, including 22
   execution warnings. No dependency or name reference changed.
3. We scanned 2,701 library files together. The two suites overlap.
   The library assessment kept all 40,104 program units, 11,973 explicit
   imports and 7,077 direct program edges. Classification agreed with
   all 86,277 selected compiler positions, comprising 38,005 program
   positions and 48,272 proofs. The selection does not cover generated
   declarations with different source spellings.

The library kept 32,617 finding records unchanged. Six line-length
findings and nine complexity warnings disappeared. At unchanged
positions, 26 fingerprints changed. Of the records with stable
fingerprints, 30 changed only the displayed excerpt and five had
an updated count. The advisory on `Lean.ImportedConsts.foldChildGroups`
still applied, with a revised count of 54 program lines instead of 55.
The number of program lines fell from 258,106 to 258,089. A proof on
line 559 moved the last scored line of `Lean.Markdown.closeBracket`
to line 558. In `Std.Time.Duration.ofNanoseconds`, excluding two
local proofs moved the last scored line from 117 to 108 and removed
four branch decisions. All six project scores and the overall score
of 95 stayed the same. Start a fresh baseline after upgrading if the
new proof boundaries affect a comparison.

### Bitwise operators and Boolean control flow

A broken line after `|||` exposed an error in how the scanner split
tokens. The last bar looked like a pattern or a fallback. The scanner
also counted the first two bars as a Boolean branch. Lean defines
[separate bitwise operators](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Notation.lean#L281-L284).
Keeping `|||` and `&&&` intact removed 418 branch counts in 128
declarations. We checked those changes against 145 occurrences of
`|||` and 128 of `&&&` in the previously scored regions. We skipped
a line comment and four lines of previously excluded proof text.

Nine warnings fell below the threshold. Four files gained between
one and two points. For example, the score for
[byte array operations](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Data/ByteArray/Extra.lean#L36)
rose from 65 to 67. See the [scope results](evidence/v1.13-scope.json)
for each declaration.

The cross-check also located a source-mode limitation in Lean's
[byte decoder](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Data/String/Decode.lean#L611-L623).
The compiler identifies the `finally` clauses at lines 611 and 757 as
proofs. In v1.13, the source scanner still counts some lines inside both,
including five of the bit masks above. Use trusted review on this syntax.

### Predicate names shared with data types

[One benchmark](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/tests/bench/sym/shallow_add_sub_cancel_grind.lean#L154-L174)
defines `Goal (n : Nat) : Prop` and also uses the
[structure called Goal](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Meta/Tactic/Grind/Types.lean#L1336).
An intermediate build excluded two values passed to a local helper.
The final scan retains those values. In a smaller
[reproduction](../tests/test_sequences.py), each mode identified
five program holes, four proof declarations and three embedded proofs.
The companion test checks relations passed to `Trans`, method receivers
and aliases in an expression. The distinction also preserves two proof
instances in `Std.Do.SPred.Laws` at lines 43 and 65.

The [input tests](../tests/test_call_conventions.py) add one, two and
zero required parameters. They compare `optParam`, an assignment and
a default computed by tactic. The examples include a predicate and a
structure of the same name, each introduced once in an open namespace
and once at the root. Both modes reported just the five program holes,
excluded three whole proofs and recognized eleven proof terms inside
functions. Changing a proof reference to `rfl` or a tactic left the
error identifiers and scores unchanged.

### Comparing changed ranges with Lean

We reprocessed the 69 affected library files individually with Lean.
The [comparison](evidence/v1.13-projection.json) records each new or
widened range, the file digest and the type evidence for that region.

- The compiler identified enclosing proof terms for 290 of 296 ranges.
- Three local proof helpers account for two more ranges in
  `Array.reverse` and `Std.Time.Duration.ofNanoseconds`. The latter
  range includes the opening `where`.
- For `Array.binInsertAux` and `List.forIn'`, the scanner excludes
  the whole local `have` declaration. Typed proof terms overlap both.
- The final two are single identifiers in `if h` and `while h` in
  [the documentation parser](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/DocString/Parser.lean#L566-L568).
  We checked those binders in the source. The compiler run left two
  entries unclassified. We make no claim of full typed coverage.



## Installed revision

The [release record](evidence/v1.13-release.json) identifies the local
wheel and source revision. We ran 323 unit and integration
tests and 42 browser tests. All 38 Anvil acceptance checks
passed across 40 requirements. The six preflight checks passed
on the same revision.

Clean installations on Python 3.11, 3.12 and 3.13 produced identical
example bundles. We tested rollback to v1.12 and upgrade to v1.13.
The clean checkout verified all five formats, the three CLI exit codes,
compiler diagnostics and a two-module Lake project. The release evidence
covers local Git. Hosting and merge clearance are tracked separately in
[the project goal](../GOAL.md#blockers).
