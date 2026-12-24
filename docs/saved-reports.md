# Read a saved assessment

You can inspect the results of a CLI run, a browser review or a comparison
without the original project. This also works for compiler results on a
machine without Lean. Treat the JSON as private project data.

1. Run `lean-assess serve`. From an extracted source kit you can run
   `python3 -m lean_assess serve` instead.
2. Visit the address printed by the command. Choose **Open report**, then
   **Choose JSON report**. Select `report.json` from a bundle, a saved
   browser export or a file created with `-f json -o results.json`.
3. Look for **Read-only** beside the file or project name. Read the gate and
   scoring policy under **Scoring**. Use **Files** for individual scores,
   [**Programs**](programs.md) for declarations and same-file references,
   **Scope** for proof exclusions and **Findings** for code locations.
   **Review changes** shows previous locations when the comparison includes
   them. Use **All changes** to filter by new or retained observations.
4. Use **Export** for the complete original JSON file. **Print current
   view** uses the visible selection. Close the tab to discard the view.

The file stays in the browser. After the page loads, reading, searching and
exporting a report work offline. The API has no report upload endpoint.
The read-only viewer cannot recover source text from an excerpt. To edit or
compare a program, start a **New assessment** with the source files or use
the CLI with `--baseline`. A new submission or a successful import replaces
the current view. Save a working copy first if you need to keep edits.
Closing the dialog or choosing an invalid file preserves the current review.

## Print a selection

Use **Export** then **Print current view**. This also works on a new
assessment or in standalone HTML. Pick the page and row you want first.

- **Findings**, **Files** and **Programs** print up to twelve rows and the
  selected detail, including the visible page of any reference list.
  For example, “13–18 of 18 matching · 146 in report” means the paper
  shows six rows from a filtered set. Scores, severity totals and gate
  reasons still refer to the full assessment.
- **Scope** prints the current page of up to 100 files. Expand entries before
  printing to include proof line ranges or details of a long directory
  list. The **Files** detail includes the first 100 declaration summaries.
- An active search is labeled. The search box and source editor are
  omitted. File names, identifiers, code excerpts and diagnostic messages
  in the assessment may still be sensitive. Check the print preview before
  sharing. Browser headers can include a local document path.

Use JSON for the full record, including every result beyond the current page.

## What a saved result tells you

The workbench displays the recorded scores, thresholds, file set and
evidence. Check who created the file and which revision they assessed before
using it for a decision. A **Saved compiler review** records an earlier run.
The viewer never runs the compiler. It checks report structure, counts,
declaration ranges, references, cycles, score arithmetic and gate consistency.
It cannot authenticate a result, examine the original programs or verify
that the saved findings are genuine.
The rulebook describes the installed version. **Scoring** uses the recorded
policy. The printed summary includes the policy and gate, including file
patterns that may disclose internal names. Long filter lists can be abbreviated.
Use the JSON for exact values. Older exports may omit resolved locations,
module directory hints and [possible moves](guide.md#possible-moves).
Each possible move links to the current finding. The viewer checks both
locations against the available records. It cannot establish program
identity or retrieve a missing baseline file.

An overall 100 can accompany a failed gate when penalties round down.
A comparison can pass a severity gate while retaining an older error.
An unscored proof-only result fails a positive minimum. Check the recorded
reason and the affected locations before interpreting any of these cases.

## File requirements

- Select one UTF-8 `.json` file, optionally with a byte order mark, up to
  64 MiB. The viewer uses the bundled `lean-code-assesser/v1` schema.
  It accepts v1 records with a three-part version number. The reviewed
  versions and tests are in the [verification record](verification-continued.md).
- A report can have at most 20,000 files and 150,000 findings. Strings are
  limited to 2,097,152 UTF-16 code units. Arrays are limited to 350,000
  entries or the smaller bound in the schema. There are at most 16 levels
  of nesting and four million array or object openings plus commas outside
  strings. A report can include at most eight gate reasons.
- The viewer rejects duplicate keys, unknown fields, invalid Unicode,
  control characters in strings, reversed ranges, broken links between
  records and inconsistent totals.
  Select the original export. For a larger project, create smaller reviews
  by module and keep the file scope consistent between revisions.
- For a standalone view use `report.html` from a trusted source. It has its
  own script policy, no connection to the local app and no file picker.
  When a browser policy prevents opening local HTML, use **Open report**
  with the JSON in the same bundle.
