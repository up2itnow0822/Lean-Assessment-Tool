# Verification record

The [specification](../SPEC.md) defines the acceptance conditions. The
[development guide](../CONTRIBUTING.md) lists the reproducible commands.
This record distinguishes release-time measurements from universal guarantees.

## v1.0 source review

The [corpus run](evidence/v1.0-corpus.json) processed each regular UTF-8 file
independently, using the default policy. Results describe source classification,
including test fixtures and deliberate negative examples. Finding counts have
no interpretation as defect rates.

| Tree | Files processed | Program units | Excluded proof declarations | Embedded exclusions | Ambiguous exclusions |
| --- | ---: | ---: | ---: | ---: | ---: |
| CSLib | 401 | 2,399 | 4,633 | 298 | 280 |
| Reference manual | 158 | 602 | 1 | 5 | 0 |
| Lean | 8,687 | 100,215 | 93,532 | 4,626 | 2,783 |

Of 9,252 Lean paths, 9,246 were processed, three symlinks were skipped,
and three invalid UTF-8 negative fixtures were explicitly recorded. The manual
contained 123 unclassified or documentation starts. Verso text and embedded
examples after a document command are outside scope.

A separate whole-project run of CSLib found 447 direct local import edges and
no detected cycles among program modules. It excluded 4,639 proof declarations
and retained 2,393 units. The six additional exclusions illustrate why supplying
related files together improves recognition of imported predicate types.

Both engines covered all 19 multiline proof ranges in Lean's two upstream
folding fixtures. A [separate comparison](evidence/v1.0-compiler.json) checked
598 declaration positions in seven standard-library files. Lean identified
425 proofs and 173 program declarations. The release source classifier matched
all 598 positions. An earlier trial missed both LawfulSingleton instances,
which motivated the pinned predicate-name index. This is a regression sample
used during development. It is neither a blind accuracy estimate nor a check
of every possible nested proof.

```sh
python3 -m tools.corpus /path/to/cslib /path/to/reference-manual /path/to/lean4 \
  --trusted-reference /path/to/lean4
python3 -m tools.semantic_oracle --trusted-reference /path/to/lean4
```

Use only trusted, matching official sources for `--trusted-reference`.
See [source provenance](sources.md) for the revisions and transfer limitation.

## Coverage and review

| Requirement | Primary evidence |
| --- | --- |
| REQ-001, REQ-004, REQ-005 | Installed report journey, rule catalog, report and SARIF schema validation |
| REQ-002, REQ-003 | Paired proof edits, Lean type mismatches, mixed goals, direct imports and standard-library classification |
| REQ-006, REQ-007 | New, retained and resolved fingerprints, absolute score gates and CLI exits |
| REQ-008 | Real symlink paths, inert Markdown and HTML, no execution by default, bounded I/O and loopback request checks |
| REQ-009 | Headless Chromium journeys, mobile viewport, same-origin requests, disconnected HTML and exports |
| REQ-010 | Offline wheel installation and isolated CLI and Lake runs |
| REQ-011 | Local groups, shadowing and cyclic module examples |
| REQ-012 | Merge-gate tests, actionlint and read-only GitHub rejection of an already merged PR |

The independent code review reproduced six initial failure groups. Regression
tests cover data-producing tactics, default arguments, source aliases, logical
line counts, diagnostics and proposition shapes. Additional probes found
expected-type and unsolved-goal issues. The bridge now checks the required
type and filters goals while Lean still retains their type information.
The independent security follow-up verified the original application issues
after changes to path traversal, Markdown rendering, resource bounds and
baseline validation. Baseline authenticity depends on storage controlled by
the reviewer. Local policy checks cannot establish live remote enforcement.

The current release status, dated evidence and external blockers are in
[GOAL.md](../GOAL.md). No remote build, paid review, market-share study or
production user adoption is implied.

## v1.1 repair and comparison study

The [first operating review](rounds.md) led to three further requirements.
The [repeat corpus run](evidence/v1.1-corpus.json) again processed 9,246 files
and covered all 19 upstream multiline ranges in both modes. More predicate
parameters are recognized. On the Lean tree the source classifier now excludes
93,728 proof declarations and retains 100,019 program units. Classification
counts are descriptive. The [compiler sample](evidence/v1.1-compiler.json)
matched 425 proof and 173 program positions with zero compiler or metadata errors.

| Requirement | Evidence |
| --- | --- |
| REQ-013 | Chromium exercised multi-file edits, precise location selection, cancellation, filtering, repeated comparisons, mobile, full JSON equality and disconnected HTML |
| REQ-014 | Comparing the unchanged file set recovered +3, one retained and one resolved. Omitting Queue.lean produced one out of scope, one resolved, and no score delta. A Markdown renderer checked literal path handling |
| REQ-015 | Independent CLI recheck at `ecce4b2` ran 36 inputs in both modes. All nine data holes had the expected lines and columns, 15 invariant pairs kept their scores, fingerprints and declaration metrics, and five changed-data pairs failed the intended gates |

Run `python3 -m tools.acceptance scope` and
`python3 -m tools.acceptance arguments` with the installed command. The second
journey elaborates the included trusted fixtures. To run the automated browser
checks, use `python3 -m unittest tools.browser_test -v` with the pinned dev tools.

Three adjacent cases from the independent review exposed mistaken positions
for named type arguments on checked getters and for a value returned inside an
Option computation. The extended `tests/test_arguments.py` checks the data and
proof positions with the source engine and Lean. The installed resource check
uses the same script inventory as the browser page builder.

## v1.2 visible edits, downloads and program types

The [second operating review](rounds.md) supplied three further requirements.

| Requirement | Evidence |
| --- | --- |
| REQ-016 | Four earlier offscreen selections became visible with the correct replacement range. The 320 and 390 pixel touch tests recorded horizontal offsets 219 and 149 for ASCII and 212 and 142 for Unicode. Two longer examples also scrolled vertically |
| REQ-017 | The installed working-copy downloads reproduced the exact submitted single file and both ZIP entries, including proofs. The original files were unchanged. Both report formats omitted six private test markers. Tests cover aliases, unsafe components, reserved devices, flat member names and file modes |
| REQ-018 | The [extended comparison](evidence/v1.2-compiler.json) matched all 869 program and 537 proof declarations at the tested positions. It included the four GetElem misses from v1.1. Separate cases cover an unfinished data branch, a proof conditional, a match returning a proposition and a shared Fin constructor in both arms |

```sh
python3 -m tools.semantic_oracle --trusted-reference /path/to/lean4 --extended
python3 -m tools.acceptance conditional
```

Both commands elaborate trusted programs. These tests check declaration positions
plus selected argument cases. At `b30a797` the independent replay of thirteen
examples yielded 26 CLI reports. Both engines identified all fifteen data holes
and excluded twenty-two proof placeholders. These figures describe selected
regression examples. They cannot establish the accuracy of a full parser or
the correctness of Lean proofs.

The [repeat source scan](evidence/v1.2-corpus.json) covered 9,246 readable
files. On Lean itself it retained 100,030 units and excluded 93,717 proof
declarations. Both engines covered all 19 upstream proof-folding ranges.
