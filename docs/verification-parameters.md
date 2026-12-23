# v1.12 · Parameters in Lean programs

A warning about an unused input can change a public API. These checks ask
whether the implementation or its signature actually references the input,
whether an edit confined to a proof can change the answer, and whether a
partially written function gets premature advice. The [review guide](parameter-review.md)
describes the distinction between a reference and a runtime dependency.

All comparisons below used Lean 4.38.0-rc2 and candidate `7d0aeec`. The
CLI and workbench were installed offline. The library comparisons used
that wheel, its extracted package or the matching source checkout. The
checks compared every packaged file to the commit. The three [source
trees](sources.md) were kept out of the distribution.

## Parameter locations and working programs

The [exercise results](evidence/v1.12-parameters.json) record expected
positions, counts and the input digests. The first exercise was the same
12-declaration program used in [round 15](reviews.md). We evaluated the
completed functions with Lean, then used the installed CLI to assess the
whole file including the unfinished implementations.

| Observation | Earlier behavior | v1.12 |
| --- | --- | --- |
| `by assumption` and `‹Nat›` supplied implicitly | Three inputs flagged despite changing results | All three recognized |
| Local constant hides `load` | Missed | Reported the parameter on line 8 |
| Three unfinished declarations | Five extra unused inputs | Three data holes, no unused advice there |
| Input used solely in a closed or incomplete proof | Same constant result | Same finding on each original binder |

The completed calls produced 16 values. The trusted assessment gave five
unused inputs and three unfinished locations, without an additional
compiler error. We checked all five report formats for proof-only names.

A separate reviewer labelled 30 parameter observations before the final
implementation. Two variants produced the same 41 values in Lean. For
each variant v1.11 missed five of 12 expected observations and added six
others. v1.12 matched all twelve start and end positions. In a third
file, the two unused inputs belonged to completed neighbors. The three
data holes and two type errors all survived. All 45 checks across source
and trusted mode passed. The source-only scans made no unused-input claims.

A generated UTF-8 file had a byte order mark, CRLF, quoted names including
`«âge total»`, 16 repeated implementation patterns and 1,409 parameters in
1,025 declarations. All 704 expected source ranges matched in trusted
mode. No declaration was left unclassified. The equivalent run without
Lean on the search path made zero CLR006 observations. The repeated patterns
exercise location handling and load. They cover only 16 coding styles.

## Independent replays

The first review found four cases involving a proof match, a promoted
warning, a callback domain and a shadowed parameter. The second review
found two more. Lean inserts arguments to induction and equality recursors
that can name the subject of a proof. Lean also stores an ordinary field
default separately, even when nothing constructs that structure. Both
specialists checked the repaired wheel before release.

- Two copies of the induction example each evaluated to `[4, 4, 5, 10]`,
  scored 99 and had one unused input. The equality cases each produced
  `[3, 3, 3, 7, 19]`, with four unused inputs and one data hole. Both
  proof-only comparisons kept all fingerprints and had no new or resolved
  findings. The initial information-level gate failed. The comparison
  gate passed because the concerns were already present.
- The field and function replay kept six generated data holes. A separate
  control kept three, along with a neighboring unused input and a real
  type error. The 18 and 15 findings respectively produced byte-identical
  exports in all five formats under strict and ordinary warnings. Proof
  defaults, an inherited field and an explicitly repaired override produced
  no extra data holes.

A former test expected the same two record holes in both modes. Lean
actually runs the default tactic at the call site. The five-variant replay
printed `count := 4` for an explicit value and `count := sorry` when the
field was omitted. The compiler comparison found one new error at that
caller. Editing its proof changed no findings. Fixing the default resolved
two errors, one at the default and one at its use. The
[updated checks](../tests/test_arguments.py) compare the expansion with
Lean's own `#print` and retain the two source positions. Both reviewers
cleared the revised message pointing to default values and macro expansions.

The [automated cases](../tests/test_parameter_usage.py) use Lean itself
for binding, execution and error recovery. The assessor reports evidence
available for the file. It cannot establish every effect of custom
elaborators, interfaces or code supplied by a foreign implementation.

## Working application and reports

The [application results](evidence/v1.12-application.json) use a local
booking program with three Lake libraries and five selected source files.
The original, proof edit, unfinished variant and repair built. Only the
unfinished variant emitted a placeholder warning. The other three produced
the same five answers per build. They were assessed in both source and
trusted Lake modes. We repeated the three comparisons on a selection of
three modules, retaining the original project root.

| Whole application | Score | New | Resolved | Gate exit |
| --- | ---: | ---: | ---: | ---: |
| Original | 99 | — | — | 0 |
| Proof edit | 99 | 0 | 0 | 0 |
| Data hole | 69 | 1 | 0 | 1 |
| Repair | 99 | 0 | 1 | 0 |

All seven pairs agreed on program counts, dependency links, findings and
decisions. The selection put one finding outside scope. It never called
that finding resolved. All 70 reports were checked, including 14 JSON and
SARIF pairs and the 26 reported SARIF positions.

A separate three-file trusted review captured six compiler-located holes
and one source token. Reopening both the original and its proof edit at
360 and 1,440 pixels showed the same 24 findings and score of 66. We
inspected 13 locations in each of eight views, with no errors or network
requests during inspection. Saved JSON was exported byte for byte. Chromium
loaded the standalone HTML bytes in an empty document with the network
disabled. This tests the document independently of any local file policy.

A second offline trial reopened the example from every release from
v1.0 through v1.11, the v1.12 sample, two comparisons, the original
exercise, the generated file and a 46,806,134-byte library assessment.
At both 320 and 1,366 pixels each of the 18 reports displayed its original
score and remained read-only. All 36 JSON downloads matched the inputs
byte for byte. The browser made no requests while inspecting the reports.
The recorded digests and sizes are in the application results above.

## Library cross-checks

The [compiler comparison](evidence/v1.12-compiler.json) records separate
studies. The selections overlap and should not be added together.

| Reference | Result |
| --- | --- |
| Compiled name positions | 38,005 program and 48,272 proof locations matched in the 86,277 selected records |
| Per-file compiler information | 2,334 matched in 36 selected modules |
| Compiler information with project imports | 15,658 matched in 68 selected modules |
| Installed compiler mode on 44 files | 1,312 program units, 1,336 proofs, 1,539 parameters, no compiler errors or missing metadata |
| Module headers | 11,973 explicit imports and 7,077 direct links matched across 2,701 files |
| Lean folding examples | 19 of 19 expected multiline proof ranges covered in each mode |

The 44 files had no CLR006 findings. This is a check for unexpected
advice on maintained code. The labelled exercises above test detection.
The compiled name comparison left out 35,859 generated positions or
other spellings. The whole-project JSON still reports 1,540 regions
of uncertainty. Those require judgment when reviewing specific files.

With only the version changed, the source-only project JSON matched
v1.10 byte for byte. Separate file scans covered 401 CSLib files, 158
reference manual files, 8,687 Lean repository files and 145 textbook
files. The Lean tree had three symbolic links and three invalid UTF-8
fixtures outside that count. See the [developer guide](../CONTRIBUTING.md)
for the comparison commands and [earlier studies](verification-continued.md)
for selection methods and scope.
