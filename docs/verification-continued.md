# Verification from v1.8 onward

See the [earlier verification record](verification.md) for versions 1.0 through
1.7 and the [source inventory](sources.md) for the pinned inputs. All figures
are measurements on the named revisions and examples. The scope excludes
judging a proof's correctness or quality.

## v1.8 programming exercises

### A proof edit must preserve a programming assessment

The [teaching lab](evidence/v1.8-lab.json) contains 17 files from the University
of Cagliari's [programming languages course](https://github.com/informatica-unica/pl-lean/tree/93b653419861de53fff995df8f14d847e7b787ce).
These are exercises with intentional blanks. We verified the Git blob IDs and
processed the files as text, without executing the course or any of its imports.
The manifest records the input digests and all 23 selected example ranges.

| Source review | Selected proofs excluded | Error findings | Changes on the 23 edits | Score before and after |
| --- | ---: | ---: | --- | --- |
| [v1.7](evidence/v1.7-lab.json) | 0 | 182 | 13 new, 2 resolved | 69 → 68 |
| v1.8 | 23 | 179 | 0 new, 0 resolved, 618 retained | 68 → 68 |

Each of the three earlier error locations belonged to a proof. After the
change, the original uncompleted programs still failed the absolute error
gate. The one-proof revision, its reversion and the bulk rewrite passed the
regression gate. Both the overall result and all six dimensions remained
unchanged. No student submission or grade was altered.

Run the following with a local copy of the pinned checkout. The study
checks the digests and edits copies in memory.

```sh
python3 -m tools.course_study /path/to/pl-lean
python3 -m tools.acceptance coursework
python3 -m tools.acceptance records
```

### Evidence from Lean

The [36-module comparison](evidence/v1.8-compiler.json) covers 1,001 program
positions and 1,333 proof positions. The static engine matched all 2,334.
Lean returned no compilation errors or missing metadata in that sample.
The additional modules exercise order relations, quantified laws, inherited
records and Boolean tests on typed receivers. Selection was deliberate.
The match rate cannot be extrapolated to other libraries or syntax extensions.

In addition to definition metadata, the trusted bridge retrieves the name
ranges of local inductive declarations, including structures and classes.
It reads the result sort after parameters from Lean's environment. This
added 32 data and 70 proof positions on the same 36 inputs. The first
comparison including these positions found eight mismatches. After the
fixes, two full comparisons produced identical records.

The following command executes the compiler. Use the official pinned
release in a trusted working directory.

```sh
python3 -m tools.semantic_oracle --extended --relations --records --trusted-reference /path/to/lean4-4.38.0-rc2
```

### What changed on the source corpus

The [full source study](evidence/v1.8-corpus.json) assessed each readable file
individually. The three reference trees contained 9,246 such files with
102,193 program units and 99,257 excluded proof declarations. Both engines
covered all 19 expected multiline proofs in the Lean folding fixtures.

| Source | Files | Program units | Excluded declarations | Embedded exclusions | Uncertain regions |
| --- | ---: | ---: | ---: | ---: | ---: |
| CSLib | 401 | 2,379 | 4,653 | 295 | 259 |
| March 2025 manual | 158 | 602 | 1 | 5 | 0 |
| Lean 4.38.0-rc2 | 8,687 | 99,212 | 94,603 | 4,526 | 2,156 |
| Additional textbook | 145 | 1,966 | 361 | 63 | 29 |

The [comparison with v1.7](evidence/v1.8-projection.json) covers all 9,391
files, including the textbook. It lists changed declaration lines and the
affected rules, names and locations. Counts depend on the fixtures. Many
of Lean's own tests intentionally include errors.

- The comparison found 928 further excluded declarations and 19 previously
  excluded program units. The latter include a dependent pair and custom
  equality or equivalence notation for types carrying data.
- Findings changed in 89 files. Of 298 removed observations, 240 were on
  excluded declarations, 53 on lines with embedded exclusions and three
  were module findings after the program graph changed. Two more had the
  same rule and source location but a new identity after the surrounding
  program text changed. Those two account for two of the 24 additions.
- Of 97 removed COR001 identities, 49 were in excluded declarations and
  47 on lines with embedded evidence, including the second tactic of a
  bound proof in `heapSort.lean`. The other error remained at the same
  location with a new identity. In `implicitReducibleFunctorComp.lean`
  line 82 still reports the missing application. Line 83 is a proof of
  naturality and no longer counts against the program.
- During review a constructor name and a documentation comment changed
  the apparent indentation of record fields. Separate tests verify both
  the program holes and the one-based columns after ignoring these
  layout differences.

### Independent controls

- [Record fields](../tests/test_record_fields.py) covers data and proposition
  fields that shadow outer declarations, named constructors, typed defaults,
  changes to proof tactics and data methods beside proof terms. The cases
  include both types of separators, term-level bindings, an explicit sort,
  a record update and a constructor from another file.
- [Inferred types](../tests/test_inferred_types.py) covers a relation that
  returns data as well as relations that return propositions. A user type
  with the same name as the standard `Trans` remains distinct.
- [Coursework](../tests/test_coursework.py) checks ordinary, named and
  explicit type arguments, notation changes across sections, local definitions,
  Boolean tests, specifications and proof edits in the same declaration as
  a program issue.

```sh
python3 -m unittest -v tests.test_record_fields tests.test_inferred_types tests.test_coursework
```

At `dc58fe7`, the independent reviewers reproduced the correct locations of
the two unfinished methods in both modes. The new data error failed the
warning gate. Four paired proof-only comparisons preserved all six scores
and the finding identities. All 60 exports omitted the proof markers.
The preceding review checked 13 record pairs and four standalone controls
in both modes. The inheritance review covered accented names, three
compiler-recognized structure headers, two forms of field access and
three genuine data holes.

### Repeating the operating studies

The [library revision check](evidence/v1.8-library-revisions.json)
assessed 1,752 files across six snapshots of Lean CLI, quote4, ProofWidgets
and Verso. We used the same pinned inputs as in v1.7, verified JSON and
SARIF against the schemas and checked all 11,609 locations against the
source. The 30 reports matched byte for byte with reverse path order
and a different hash seed. Both Verso import counts still agreed with
an independent lookup, at 1,134 and 1,227 links.

Each quote4 snapshot gained two excluded proof declarations. Four formatting
observations disappeared per Verso snapshot after projecting out Boolean
evidence. A `panic!` observation in `PublicName.ofString!` retained
its location but acquired a different fingerprint after the surrounding
proof text was removed. Comparing library revisions within this release
found zero additions or removals on files whose bytes were unchanged.

The [108 proof rewrites](evidence/v1.8-proof-edits.json) retained 194
observations in both modes. Twelve data changes lowered the score from 93
to 69 and their repairs restored 93. The [two-library package](evidence/v1.8-layout.json)
kept all three imports across eight reviews. The proof-only revision preserved
100 in both modes. Its real data error scored 69, failed the gate and resolved after repair.
