# Lean Assessment Tool

Review Lean 4 programs across correctness, conciseness, formatting, security,
clarity and cohesion. Each finding has a source location, an evidence type, a
confidence level and a suggested change. Recognized proofs are removed before
scoring. A proof-only file gets no score.

Run locally with Python 3.11 or newer. Source review has no runtime dependencies.
The optional compiler mode targets Lean 4.38.0-rc2. Source mode flags likely
literal mistakes such as `def count : Nat := false`. A clean report cannot
establish that the code compiles.

A trusted assessment reports [failed `#guard` checks](docs/assertions.md)
at the assertion, including regressions that still type-check. The default
scan counts recognized checks without running them. Neither mode counts
checks as functions or awards points for adding more of them.
If Lean leaves a local recursive helper unresolved, inspect **Scope**
for [the affected checks and how to retest them](docs/assertions.md#when-lean-leaves-a-check-unresolved).

For coursework, `def active : Bool := sorry` is unfinished code.
An `example : active := by sorry` supplies evidence that `active` is true.
The source scanner reports the first hole and excludes the second. Inspect
the proof ranges in **Scope** before using a score for a review. See
[function inputs and deferred values](docs/function-inputs.md) for a
worked example that includes both kinds of hole on one line.
[Reading custom notation](docs/judgments.md) shows how a program
can carry a proposition and still need a value.

A review warning on `launch` may point to `IO.Process.run` under a local
name. The [reference guide](docs/references.md) shows how to distinguish
that case from a parameter named `launch` and how to check what Lean resolved.

The scanner distinguishes markup in `html%{…}` and ProofWidgets `jsx%{…}`
from the Lean expressions inside them. For example, `html%{<p>sorry {(sorry : String)}</p>}`
has one unfinished program value. See [what counts](docs/guide.md#what-counts)
for proof boundaries and limits on custom syntax.

In a [Verso document](docs/documents.md) an example can contain `sorry`.
Check **Scope** to see where the document starts. The scanner skips the
example and still checks the Lean code after the closing fence.

## Start here

Clone the repository and run the bundled example. If you already have the
source, start with the third command in its root folder. The installed command
is `lean-assess`. Older installations use the same package name and report format.

```sh
git clone https://github.com/up2itnow0822/Lean-Assessment-Tool.git
cd Lean-Assessment-Tool
python3 -m lean_assess examples
python3 -m lean_assess serve
```

Visit [the local workbench](http://127.0.0.1:8317/). Click **New assessment** to
paste Lean or choose files. Use **Choose project folder** to keep module paths
such as `East/Basic.lean` and `West/Basic.lean`. Review the selection before
submitting. See [folder review](docs/guide.md#review-a-project-folder) for
limits and exclusions. Select a dimension to narrow the findings, click a
finding for the suggested change, then use **Scope** to check the exclusions.
Select **Edit at line** to try a fix. **Compare revision** keeps the other files in
scope and shows the change in score, new, retained and resolved findings. Review
previous locations under **Review changes**. Revisions live only in this tab.
The app leaves original files on disk unchanged. To keep your edits, choose
**Export** and use **Working copy** after assessing them. Folder reviews save
a ZIP with the relative paths. A single pasted program or individually
selected file downloads as a Lean file. Both include proofs and comments. The separate HTML
and JSON reports contain excerpts and results. Stop the server with Ctrl+C.

To [print a selection](docs/saved-reports.md#print-a-selection), use
**Export** then **Print current view**. The page identifies the active
filters and the portion of the report you selected.

Choose **Open report** to review a saved JSON file up to 64 MiB. The viewer
keeps the file in the browser. It shows the original scores, gate, locations,
proof exclusions and changes, including compiler results, without needing
the project. Save any working copy first. See [saved reports](docs/saved-reports.md).

To install the command into a virtual environment, use the distribution wheel.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install --no-index --no-deps ./lean_code_assesser-*.whl
lean-assess doctor
```

To install from a source checkout, run `python -m pip install .` at the
repository root. Building the wheel requires setuptools 77.0.3 or newer.
Once installed, `lean-assess` works from any directory in that environment.

Open **Programs** to [find any declaration](docs/programs.md) and follow
its same-file references in either direction. The [telescope workshop](docs/workshop.md)
walks through all six dimensions and five failing checks, including a
private note that appears on a public display. Try the
[refund example](docs/programs.md#which-value-does-the-caller-still-owe)
to see why a missing amount and an unfinished approval proof get
different results.

## Review a change

```sh
lean-assess examples --bundle first-review
lean-assess examples --baseline first-review/report.json --fail-on warning
lean-assess examples -f sarif -o changes.sarif
lean-assess rules COR003
lean-assess schema
```

Reports are written only to new paths. The bundle contains interactive HTML,
text, Markdown, JSON and SARIF 2.1.0. JSON is the baseline format. Keep the same
input root, mode and policy for comparable findings. A regression gate evaluates
new findings. Score floors always evaluate the full current assessment. A changed
file set suppresses the score delta and reports missing files separately.

**After a refactor**, choose **Review changes**. A [possible move](docs/guide.md#possible-moves)
shows an earlier location and a matching new finding. Open the current
finding to check the code. The hint cannot exempt a new error from a gate.
Open **Scoring** for the actual rule settings, exclusions and score floors.

**A score of 100 can still have findings.** Scores are rounded. In HTML a
failed gate appears beside the score and the reason appears above the findings.
Without a failed gate, the panel highlights the count at the highest severity
present. Click a dimension or focus it and press Enter to filter the findings.

| Exit | Meaning |
| --- | --- |
| 0 | Review completed and any configured gates passed |
| 1 | A configured gate failed. The report is still available |
| 2 | Input, configuration or execution failed |

## Scan part of a repository

Run from the checkout root. Keep `--project-root .` on both scans so a file
keeps its full relative path in the baseline and in every SARIF location.

```sh
lean-assess examples --project-root . -f json -o before.json
lean-assess examples/Dispatch/Review.lean --project-root . --baseline before.json --fail-on warning --bundle targeted
```

The second command reviews just the requested file. The other file is out of
scope. [Repository scans](docs/guide.md#repository-paths) explains anchoring
relative to a different working directory and the limits of partial reviews.

## Scan a project with several libraries

If `import Transit.Types` refers to `packages/domain/Transit/Types.lean`,
include the directory above `Transit`. Repeat for each library.

```sh
lean-assess . --project-root . --source-root packages/domain --source-root apps/mobile/logic --bundle campus
```

In HTML, open **Scope** to inspect the module mapping. When there are
unresolved paths, **Review paths** jumps to the relevant section.
Explicit directories replace the default search under `.`, `src` and `lib`.
Include `--source-root .` for modules at the repository root. Read
[Source directories](docs/guide.md#source-directories) before comparing
results in a project with a custom Lake layout.

## Compiler evidence

Source mode reads text without running Lean, Lake, project scripts or macros.
It can follow selected declarations, explicit imports and a pinned
[CSLib interface](docs/sources.md#cslib-program-boundaries) offline.
It cannot determine every type or parse every syntax extension. For a project
you trust enough to build, run one of the following commands.

```sh
lean-assess --trusted-lean examples
lean-assess --trusted-lake MyProject
```

Run the second command at the Lake root after building dependencies. Both modes
can execute arbitrary code during elaboration, including code in imports and
proofs. Never enable them for untrusted input. The browser app is source-only.

## Interpret the results

A high score means fewer observed issues under the recorded policy. It does
not establish the intended behavior of a program, validate proofs or certify
security. Inspect errors and important warnings before comparing scores.

- [Assessment guide](docs/guide.md) explains usage, settings, scoring and limits.
- [Rule reference](docs/rules.md) gives the evidence and repair for each rule.
  See [reviewing a simplification](docs/branches.md) for examples where
  removing an identical branch can change observable behavior.
- [Verification record](docs/verification.md) describes test evidence and scope.
  The [parameter and library checks](docs/verification-parameters.md) cover
  program execution, proof changes and 86,277 selected compiler locations.
  The [executable check study](docs/verification-assertions.md) compares
  source, compiler and offline results on program checks and callbacks.
  The [input and scoring study](docs/verification-inputs.md) checks
  missing values, proof arguments and grade thresholds in both modes.
  The [reference study](docs/verification-references.md) checks
  imported calls, local names and operation warnings in both modes.
  The [classroom study](docs/verification-branches.md) traces two
  pricing faults, 25 simplifications and 119 missing program values.
  The [folder study](docs/verification-folders.md) compares 49 files,
  32 local program links and three repairs across browsers and the CLI.
  The [notation study](docs/verification-notation.md) checks 97 course
  markers and tests whether the enclosing type needs a program or a proof.
  The [refactor study](docs/verification-refactors.md) follows 670 observations
  across files and checks the effects of grading policies.
  The [document study](docs/verification-documents.md) follows 193 unfinished
  values across 238 files with prose, executable code and proofs.
- [Source review](docs/sources.md) records source provenance and research.
- [Security policy](SECURITY.md) describes the trust boundaries.
- [Developer guide](CONTRIBUTING.md) covers verification and the merge gate.
- [Project goal](GOAL.md) records the objective and evaluation rounds.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
See [NOTICE.md](NOTICE.md) for attribution and details of the indexes
generated from Lean and CSLib. The license covers the tool. Reviewing a program
does not change that program's license.
