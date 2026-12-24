# v1.17 · Reviewing a project from a folder

ParseIt has three files named `Basic.lean`. Selecting individual files
lost the directories needed to tell them apart. Choosing the project's
root folder now keeps all three paths. The root's own name stays out
of the assessment. A [working copy](guide.md#review-a-project-folder)
keeps the reviewed source paths, including after an edit.

## Did the browser review the same code as the CLI?

We pinned [CSV](https://github.com/Proven-Commons/csv/tree/9d15dc85f786e7b99b2bb6c6e6b72db79ee1c9b4),
[Tabular](https://github.com/nathanial/tabular/tree/e8d822d55d865dd837f43e0a7beabb3754fe53e6)
and [ParseIt](https://github.com/fgdorais/lean4-parseit/tree/ef1ef229e1bdf3d05afef26249dab75e4b840022).
The [previous test](evidence/v1.16-projects.json) showed zero links
between program files for the first two projects in the browser.
ParseIt had eight repeated filenames and could not be submitted.

| Project | Source files | Program units | Program links | Findings | Original score | Missing value | Restored |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CSV | 6 | 27 | 1 | 6 | 99 | 69 | 99 |
| Tabular | 14 | 76 | 20 | 12 | 98 | 69 | 98 |
| ParseIt | 29 | 328 | 11 | 58 | 99 | 69 | 99 |

The [installed CLI and browser](evidence/v1.17-projects.json) agreed
on all 49 paths, the 32 direct program links, all six scores, findings
and proof exclusions. We compared the assessment apart from the CLI's
gate decision. A separate header parse found 92 explicit imports.
Eighty point inside these projects. Only 32 connect files that both
contain code under review. Compare the same set of files, especially
when a CLI configuration, hidden file or generated directory is involved.

Fourteen CLI runs produced 70 reports. Changing input order and the
hash seed left all five formats byte-identical. Changing 13 proof terms
in CSV and four in ParseIt preserved the scores and finding identities.
Each deliberately missing value produced a new `COR001` finding.

| Project | Edited path | Line | Column |
| --- | --- | ---: | ---: |
| CSV | `Csv/Value.lean` | 40 | 38 |
| Tabular | `Tabular.lean` | 73 | 3 |
| ParseIt | `ParseItExamples/Roman.lean` | 37 | 3 |

No project code ran. Counts of checks, including 276 in ParseIt, do
not establish that they pass. Four regions of ParseIt were marked
uncertain. Review those regions before relying on the score.

## Does extra material affect the grade?

Three program modules from the reference manual contain eight units. We selected
`Manual/Meta/CustomStyle.lean`, `Manual/Meta/SpliceContents.lean`
and `Manual/Meta/Lean/IO/Context.lean`. We reviewed them separately
and alongside two unscored groups from the [source inventory](sources.md).

| Selection | Files | Program units | Proofs excluded | Findings | Score |
| --- | ---: | ---: | ---: | ---: | ---: |
| Empty modules from Lean's Lake tests | 22 | 0 | 0 | 0 | N/A |
| Cslib relation files | 3 | 0 | 113 | 0 | N/A |
| Manual implementation files | 3 | 8 | 0 | 11 | 95 |
| All three groups | 28 | 8 | 113 | 11 | 95 |

Adding `Basic.lean`, `Confluence.lean` and `Termination.lean` from
`Cslib/Foundations/Relation` and the empty modules preserved every
finding and dimension. The empty files still belong in the ZIP.

## What passed in each browser?

We repeated the project changes from a folder in Chromium 156,
Firefox 153 and WebKit 26.5 on Linux. At 1,366 and 320 CSS pixels,
each engine handled 11 submissions, including edits and restorations.
All **66 submissions** agreed with the CLI. The JSON, HTML and working
copy exported at each step matched across browsers and widths.
**Edit at line** selected the right occurrence of `sorry` in each of
the three changed files. Restoring the value resolved one finding.
The 24 checks on the four groups above also preserved all source bytes.

We opened 146 distinct CLI reports from 18 versions in Chromium at
both widths. There were 94 source reports, 52 trusted reports and 38
failed gates. All 292 openings showed the recorded scores and gate
outcomes. Downloading the JSON returned the original bytes, including
for a 46,867,975-byte standard library report.

The [browser record](evidence/v1.17-browsers.json) distinguishes two
ways we checked local file use. Chromium and Firefox ran with
Playwright's offline mode enabled when opening saved results. In
WebKit this mode also blocked a three-byte in-memory file on a blank
page. We blocked HTTP and HTTPS requests directly for WebKit. Opening
and re-exporting saved reports made no requests in any of the three.
These tests did not exercise native phone pickers, platform-specific
link handling or ZIP extraction on other operating systems.

## Keeping edits and names intact

The [independent reviews](evidence/v1.17-reviews.json) found three
problems across the first two candidates. A Greek filename could
collide with its uppercase spelling. A carriage return could move
the editor off the requested line. A browser could accept a filename
the server would reject only after it replaced the draft.

The browser now checks the server's supported character ranges
before changing the editor. The server validates paths independently.
The editor computes a target from original line endings and locates
it in the browser's normalized text. Both reviewers cleared `95723fd`.

Across Python 3.12 and Chromium, 39,283 spellings in 18,987 character
families gave the same grouping and rejection decisions within each
family. One internal key differed for U+10791. Unicode versions can
differ across platforms. A working copy is a source archive. Check it
before extracting, keep your original project, and use the CLI for
unusual paths and checks on links in the filesystem.

## Installation and release

The [release record](evidence/v1.17-release.json) covers the 78 package
files built from `95723fd`. The same wheel reproduced the five sample
reports on Python 3.11, 3.12 and 3.13. We checked installation, rollback
to 1.16 and upgrade to 1.17. The full run passed 438 unit and integration
tests, 52 browser tests, all 57 acceptance checks covering 55 requirements
and six preflight checks. One earlier analysis timed out on Pyright's
second batch. A complete rerun passed both batches on the same revision.
These checks ran locally. Repository creation was unavailable during this study.
