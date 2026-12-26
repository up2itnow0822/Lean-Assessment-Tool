# v1.15 · When a name changes the assessment

A map read needs a key and evidence that the key exists. Which argument
is the proof depends on the function. Similarly, `launch` can refer to a
process API, a local number or an unrelated field. This study measures
how the scanner distinguished these cases. See the [function input
guide](function-inputs.md) and [reference guide](references.md) for
examples to try.

We ran the installed v1.15.0 wheel built from `57c44a7` with Python
3.12 and Lean 4.38.0-rc2. The [release details](evidence/v1.15-release.json)
give the tested revision, wheel digest and local checks. The
[original results](evidence/v1.14-names.json) and
[retest](evidence/v1.15-names.json) use the same exercises.

## Membership and bounds

We populated four collections with the key 3 and, for the maps, value 21.
We checked 15 reads covering ordinary lookups, keys, indexed elements and
the first and last elements. Each appeared three ways, using a full
name, an open namespace and a method call. Lean checked 45 expected
answers with `import Std` and again with four individual imports. A
separate file had 14 answers involving conversions, representations,
strings and character boundaries.

| Exercise | Proof inputs | Deliberate missing values | Initial score | Proof edits only | Missing values | After repair |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All of Std | 45 | 27 | 100 | 100 | 69 | 100 |
| Four narrower imports | 45 | 27 | 100 | 100 | 69 | 100 |
| Other imported functions | 14 | 8 | 97 | 97 | 67 | 97 |

These scores held in both modes. The default command had an empty
`PATH`. We also explicitly trusted these checked files for the Lean
command. After the clean run, each exercise went through four changes.

1. Leave every proof argument unfinished. The v1.14 source engine
   had charged proofs in all three files. Neither v1.15 mode changed
   a score or finding identity.
2. Leave the indicated **data** arguments unfinished. Every new error
   appeared at its expected position and the error gate failed.
3. Rewrite the proofs, keeping the faulty data. Every existing finding
   kept its identity. The comparison gate passed because there were no
   additional errors. The low scores remained visible.
4. Supply the data and leave the proofs unfinished. All data errors
   resolved and every score returned to its initial value.

## Ordinary names and sensitive operations

The controls included 78 computed answers with names also used by
operations. The table counts findings from the target rules. The
numeric example still has lower-priority advice and scores 97.

| Observation in each mode | v1.14 | v1.15 |
| --- | ---: | ---: |
| Spurious findings on the numeric controls | 122 | 0 |
| Expected operation references found, out of 60 | 18 | 60 |
| Other definitions flagged among 24 controls | 6 | 0 |
| Expected references found in nine library files, out of 14 | 5 | 14 |

The operations were `IO.Process.spawn`, `IO.Process.output`,
`IO.Process.run`, `IO.FS.removeFile`, `IO.FS.removeDir` and
`IO.FS.removeDirAll`. We stored function values without applying
them. Lean checked what each name meant by definitional equality.
The 84 proof declarations stayed out of the grade. The warning gate
caught the 60 references. In trusted mode the findings identified
the compiler evidence. In source mode the same positions were
inferred from program text, scope and bundled metadata.

A separate Lean query checked the references within supported
declarations in the nine distribution files. The exercise verifies
identity and positions. It establishes neither that a function was
called nor that any call was unsafe. Across the six exercises,
36 assessments produced 180 exports. We checked JSON locations
against SARIF and the embedded data in HTML, plus the proof-only
markers in the comparison exercises.

## Distribution and individual files

The [library record](evidence/v1.15-library.json) contains the counts
and digests. The verification script regenerated the input table,
predicate names, public names and keyword list with Lean and checked
every byte. The table includes 1,290 selected signatures with proof
inputs, 1,329 receiver links and 61 accessor entries. Its 1,884 module
rows describe the relevant part of the public import graph. Custom
notation and names outside the recorded or selected modules can still
need a compiler check.

With all of Init, Std and Lean in one assessment, 2,701 files
contained 40,104 program units and 257,768 program lines. The
scanner excluded 48,381 declarations and 4,154 embedded regions.
It recorded 989 uncertain regions. The compiler comparison agreed
on **86,277 selected locations**, including 38,005 program
declarations and 48,272 proofs. It left 35,859 generated or
differently spelled entries outside the comparison. The independent
header check found all 11,973 explicit imports and 7,077 local
program edges with no extra edges.

Compared with v1.14, nine new embedded exclusions and five wider ones
lay inside Lean-confirmed proof terms. No previous range was lost.
The additional nine operation warnings matched the compiler query.
The five removed partial-access warnings had pointed to a declaration
label and four recursive references in the function being defined.

We also reviewed 9,391 files independently, so a file could no longer
rely on every other module being selected. This covered 8,687 readable
Lean distribution files, 401 CSLib files, 158 from the manual and
145 textbook examples. Results changed for 113 files. Lean confirmed
all four declarations newly excluded as proofs in this setting.

Of 303 new and 64 widened embedded ranges, **340** were in 81
Init and Std files. All 340 lay within compiler-identified proof terms.
No tested range was lost. The other 27 were reviewed as source in
seven test files. Two are membership arguments in an HTTP multimap.
Twelve are unfinished bounds or membership arguments to ordered
collection reads. Thirteen extend an existing proof span to include
its parentheses. Those seven files were not executed. Individual
assessments are distinct from the combined-project run, so their
counts should not be added together.

## Independent review and offline use

[Two reviewers](evidence/v1.15-reviews.json) cleared the same source
archive. The code review found ten issues on earlier revisions. These
included expression-local `open`, local patterns, parameter shadowing,
anonymous instances and deferred tactics. Replaying 25 original
exercises in both modes cleared every issue. Five proof-only pairs
stayed at 100 in each mode. A nearby control kept 16 missing data
positions among 18 excluded proofs.

The defensive reviewer checked trust boundaries, local output,
browser handling and proof visibility. A stored tactic can refer to
a parameter only when expanded at a caller. Two additional unused
parameter notices in the compiler report for that example are
explained by [the parameter policy](parameter-review.md).
The two modes agreed on the missing data and the operation reference.

Offline Chromium opened 53 distinct saved reports from v1.0 through
v1.15 at widths of 320 and 1,366 pixels. Eighteen reports used compiler
evidence. Eight had failed gates. All 106 views preserved the original
scores and decision. Every JSON download was byte-identical. No page
error, unexpected request or page-wide horizontal overflow occurred.

The full run passed 411 automated tests and 43 browser tests
with no skips. Anvil recorded 49 passing acceptance checks covering
all 48 requirements, plus six local release checks. All 71 package
files matched the source. We checked a clean installation, Python 3.11,
3.12 and 3.13, rollback to v1.14 and upgrade to v1.15. A repeated
static analysis timed out during concurrent compiler tests. The full
rerun completed with no findings. Results are local. GitHub refused
repository creation and no remote checks or merges took place.

## Reproduce selected checks

Use the [developer prerequisites](../CONTRIBUTING.md). The first
command runs only reviewed tests in this checkout. The other commands
use the pinned official distribution. Enable trusted review only on
source and dependencies you trust.

```sh
python3 -m unittest -v tests.test_term_scopes tests.test_default_bindings tests.test_operations tests.test_operation_contexts tests.test_library_inputs
lean --run tools/InputOracle.lean | diff -u lean_assess/std-inputs.txt -
lean --run tools/RecursorOracle.lean | diff -u lean_assess/init-recursors.txt -
lean --run tools/ExportTypeInputs.lean | diff -u lean_assess/init-types.txt -
lean --run tools/ExportTypeInputs.lean layouts | diff -u lean_assess/init-layouts.txt -
python3 -m tools.library_study --trusted-reference /path/to/lean4-4.38.0-rc2
```
