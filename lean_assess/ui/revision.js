// Keep only the prior score and finding references. Source stays in this tab until reassessment.
function previousReview(report) {
  const observations = Object.create(null);
  for (const f of report.files) observations[f.path] = [];
  for (const d of report.findings) {
    const row = [d.fingerprint, d.rule, d.line];
    if (report.files.length > 1 && d.move_key) row.push(d.move_key);
    observations[d.path].push(row);
  }
  return { overall: report.score.overall, observations };
}

function scopeChanged(c) {
  return Boolean(c.missing_files?.length || c.added_files?.length);
}

function changeDetail(c) {
  const box = dialog("Assessment changes");
  const changed = scopeChanged(c);
  box.append(
    el(
      "p",
      "desc",
      changed
        ? "The file set changed. Findings on missing files are out of scope. Scores cannot be compared."
        : "Resolved findings were present in the previous assessment and no longer appear on the same files. Locations refer to the earlier code.",
    ),
  );
  if (c.possible_moves?.length) showMoves(c, box);
  for (const [key, text] of [
    ["missing_files", "Missing files"],
    ["added_files", "Added files"],
  ]) {
    if (!c[key]?.length) continue;
    box.append(el("h3", "", text));
    for (const path of c[key].slice(0, 50)) box.append(el("p", "mono hint", path));
    if (c[key].length > 50) box.append(el("p", "hint", "Showing the first 50. Full list in JSON."));
  }
  if (c.resolved_findings?.length) showResolved(c, box);
}

function showMoves(c, box) {
  const moves = c.possible_moves;
  const entries = new Map(state.report.findings.map((d, index) => [d.fingerprint, index]));
  const missing = new Set(c.missing_files);
  const list = el("section", "moves");
  list.append(
    el("h3", "", count(moves.length, "possible move")),
    el(
      "p",
      "desc",
      "The program tokens and warning match across paths. This may be a copy. The current finding still counts as new.",
    ),
  );
  const more = button("Show more possible moves", append, "link");
  let offset = 0;
  function append() {
    for (const { previous, current } of moves.slice(offset, offset + 25)) {
      const index = entries.get(current);
      const d = state.report.findings[index];
      const prior = missing.has(previous.path) ? "file out of scope" : "resolved at this path";
      const item = el("div", "resolved");
      item.append(
        el("strong", "", `${d.rule} · ${d.title}`),
        el("p", "hint mono", `From ${previous.path}:${previous.line} (${prior})`),
        el("p", "mono", `To ${d.path}:${d.line}:${d.column}`),
        button("Open current finding", () => view.goToFinding(index), "link"),
      );
      list.append(item);
    }
    offset += 25;
    if (offset < moves.length) list.append(more);
    else more.remove();
  }
  append();
  box.append(list);
}

function showResolved(c, box) {
  box.append(el("h3", "", count(c.resolved, "resolved finding")));
  const records = [...c.resolved_findings].sort((a, b) => a.path.localeCompare(b.path) || a.line - b.line);
  const rules = new Map(boot.rules.map((r) => [r.id, r.title]));
  const more = button("Show more", () => append(), "link");
  let offset = 0;
  function append() {
    for (const d of records.slice(offset, offset + 25)) {
      const item = el("div", "resolved");
      item.append(
        el("strong", "", [d.rule, rules.get(d.rule)].filter(Boolean).join(" · ")),
        el("div", "mono hint", `${d.path}:${d.line}`),
      );
      box.append(item);
    }
    offset += 25;
    if (offset < records.length) box.append(more);
    else more.remove();
  }
  append();
}

function changeLabel(delta, changed) {
  if (changed) return "Scope changed";
  if (delta === 0) return "Score unchanged";
  if (delta == null) return "No score comparison";
  return `Score ${delta > 0 ? "+" : ""}${delta}`;
}

function changeCounts(c, changed) {
  let counts = `${c.new} new · ${c.retained} retained · ${c.resolved} resolved`;
  if (changed && c.out_of_scope !== undefined) counts += ` · ${c.out_of_scope} out of scope`;
  if (c.possible_moves?.length) counts += ` · ${count(c.possible_moves.length, "possible move")}`;
  return counts;
}

function changeSummary(c, failed) {
  const row = el("div", "changes");
  const changed = scopeChanged(c);
  const delta = changeLabel(c.score_delta, changed);
  row.classList.toggle("caution", Boolean(failed || changed || c.new || c.score_delta < 0));
  const label = el("strong", "", delta);
  label.prepend(icon("compare"));
  row.append(label, el("span", "", changeCounts(c, changed)));
  if (changed || c.resolved_findings?.length) {
    const action = button("Review changes", () => changeDetail(c), "link");
    action.append(icon("arrow"));
    row.append(action);
  }
  return row;
}

function revealHorizontally(code, prefix, style) {
  code.scrollLeft = 0;
  if (!prefix || code.scrollWidth <= code.clientWidth) return;
  // Measure with the actual font and tab stops. Unicode scalars occupy different widths.
  const ruler = el("span", "source-ruler", prefix);
  ruler.style.font = style.font;
  ruler.style.tabSize = style.tabSize;
  ruler.style.letterSpacing = style.letterSpacing;
  $("body").append(ruler);
  const x = ruler.getBoundingClientRect().width + Number.parseFloat(style.paddingLeft);
  ruler.remove();
  code.scrollLeft = Math.max(0, x - code.clientWidth / 4);
}

function selectPosition(code, finding, source) {
  code.focus();
  code.scrollTop = code.scrollLeft = 0;
  if (!finding?.line) return;
  // Source counts a lone carriage return as a column. A textarea displays it as a
  // line break of the same UTF-16 length. Position by source, scroll by display.
  const lines = source.replaceAll("\r\n", "\n").split("\n");
  const text = Array.from(lines[finding.line - 1] || "");
  const offset = lines.slice(0, finding.line - 1).reduce((n, s) => n + s.length + 1, 0);
  const position = (col) => offset + text.slice(0, col - 1).join("").length;
  code.setSelectionRange(position(finding.column), position(finding.end_column));
  const style = getComputedStyle(code);
  const visible = code.value.slice(0, code.selectionStart).split("\n");
  revealHorizontally(code, visible.at(-1), style);
  const height = Number.parseFloat(style.lineHeight);
  code.scrollTop = Math.max(0, (visible.length - 1) * height - code.clientHeight / 2);
}

class SourceEditor {
  constructor(box) {
    this.files = null;
    this.label = el("p", "hint", "Or paste a program");
    this.label.setAttribute("role", "status");
    this.chooser = el("select", "file-choice");
    this.chooser.setAttribute("aria-label", "Source file");
    this.chooser.hidden = true;
    this.chooser.addEventListener("change", () => this.select(this.chooser.value));
    this.code = el("textarea");
    this.code.placeholder = "Paste Lean 4 code here…";
    this.code.setAttribute("aria-label", "Lean source");
    this.code.spellcheck = false;
    this.code.wrap = "off";
    this.code.autocomplete = "off";
    this.code.addEventListener("input", () => {
      if (this.files) this.files[this.path] = this.prefix + this.code.value;
    });
    this.note = el("div", "edit-note");
    this.note.hidden = true;
    box.append(this.label, this.chooser, this.note, this.code);
    this.code.focus();
  }

  populate(files, finding = null, folder = null) {
    this.files = files ? { ...files } : null;
    this.folder = folder;
    const paths = Object.keys(files || {});
    this.chooser.hidden = paths.length < 2;
    this.chooser.replaceChildren(...paths.map((p) => new Option(p, p)));
    this.label.textContent =
      paths.length > 1
        ? `${count(paths.length, "file")} · Select a file to edit`
        : paths[0] || "Or paste a program";
    if (folder) {
      this.label.textContent += " · Folder paths kept";
      if (folder.skipped) this.label.textContent += ` · ${count(folder.skipped, "file")} skipped`;
    }
    this.select(finding?.path || paths[0], finding);
  }

  select(path, finding = null) {
    this.path = path;
    this.chooser.value = path || "";
    const text = this.files?.[path] || "";
    this.prefix = text.startsWith("\uFEFF") ? "\uFEFF" : "";
    const source = text.slice(this.prefix.length);
    this.code.value = source;
    this.note.hidden = !finding?.rule;
    this.note.replaceChildren();
    if (finding?.rule)
      this.note.append(
        el("strong", "", `${finding.rule} · Line ${finding.line}`),
        el("div", "", finding.advice),
      );
    selectPosition(this.code, finding, source);
  }

  batch() {
    const files = this.files || { "Input.lean": this.code.value };
    for (const [path, text] of Object.entries(files)) {
      if (!this.folder && !text.trim()) {
        if (this.files) this.select(path);
        throw new Error("Paste a Lean program or choose at least one file. Each file needs text.");
      }
    }
    return { ...files };
  }
}

Object.assign(view, { changeSummary, previousReview, SourceEditor });
