# Find a declaration and trace its uses

Use **Programs** to inspect a declaration even when it has no findings.
Try [a complete review](workshop.md) or open an assessment you already have.

| Task | Control |
| --- | --- |
| Find a name or path | Search in **Programs**. Results include the filename and line. The search ignores case. |
| Review one file | Select it under **Files**, then choose **Browse all programs**. **Clear file filter** restores all files while keeping any typed query. |
| Review the public surface | Select **Public**. **Internal** shows named entries the report does not classify as public. **Unnamed** includes program examples and commands. |
| Skip ahead | With at least three result pages, enter a page number and press Enter or **Go**. Use the arrows for adjacent pages. |
| Read the code | In a live working copy, **Edit at line** opens that file at the start of the declaration. Saved reports contain metadata and excerpts only. |

### Follow a dependency

Select a row. The detail shows the kind, visibility, path, source line,
program length, parameter and decision counts, and whether a docstring
was recorded. A decision count describes recognized branching syntax.
It does not count runtime paths or predict test coverage.

- **Uses** lists direct same-file references recorded for this declaration.
  A reference in the signature can point to a type.
- **Referenced by** goes the other way. An empty list is insufficient
  evidence to remove a definition. Other files, notation, re-exports,
  implicit arguments and generated code can use it.
- **Back to previous program** restores the previous page, filters and
  keyboard focus on the link you followed. **Return to program list** moves
  focus to the selected row. Changing the selection directly begins a new trail.

Following a link scopes the list to that file and clears filters that might
hide the target. If a referenced name has multiple declarations, the report
keeps its spelling without assigning the use to one of them. Search that
name and inspect the source. A source assessment uses name and scope
heuristics. Compiler classification improves some boundaries. Neither
mode provides a whole-project call graph.

### Check coverage before comparing

**Files** includes a short summary of the first 100 declarations per file.
**Programs** covers the entire set. Recognized proofs are excluded. See
**Scope** for their ranges, unconfirmed checks and unclassified starts.

In **Scope**, use the arrows above the file list to review up to 100 paths
per page. **Review changes** separates missing files from added files.
Lists longer than 25 paths have independent search and paging controls.
Missing paths can explain fewer findings. When the path set changes, the
report withholds the score difference. See [reviewing saved evidence](saved-reports.md).
