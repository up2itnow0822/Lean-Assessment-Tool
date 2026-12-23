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
