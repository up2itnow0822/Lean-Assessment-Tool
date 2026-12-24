const pageSize = 12;

function showFinding(d) {
  const side = $("detail"),
    line = el("div", "title-line");
  line.append(tag(d.severity), el("code", "", d.rule), el("span", "hint", cap(d.dimension)));
  if (d.state !== "observed") line.append(el("span", "chip", cap(d.state)));
  const fix = el("div", "suggest");
  fix.append(el("h3", "", "Suggested change"), el("p", "", d.advice));
  side.append(
    line,
    el("h2", "", d.title),
    el("p", "", d.message),
    el("span", "label", "Location"),
    el("code", "path", `${d.path}:${d.line}:${d.column}`),
  );
  const old = state.origins?.get(d.fingerprint);
  if (old) {
    side.append(
      el("span", "label", "Possible move from"),
      el("code", "path", `${old.path}:${old.line}`),
      el("p", "hint", "Same program tokens and warning. This still counts as a new finding."),
    );
  }
  if (d.excerpt) {
    const sample = el("pre");
    sample.append(el("span", "", d.line), document.createTextNode(d.excerpt));
    side.append(sample);
  }
  side.append(
    el("span", "hint mono", d.declaration),
    fix,
    el(
      "p",
      "meta",
      cap(d.confidence) +
        " confidence · " +
        (d.evidence === "compiler" ? "Lean compiler" : "Source analysis"),
    ),
    button(`View rule ${d.rule}`, () => view.ruleBook(d.rule), "link"),
  );
  if (state.files) {
    const edit = button(`Edit at line ${d.line}`, () => view.revise(d), "edit");
    edit.prepend(icon("edit"));
    side.append(edit);
  }
}

function showFile(f) {
  const side = $("detail");
  side.append(
    el("h2", "", f.path),
    el("p", "", `${count(f.units, "program unit")} · ${count(f.program_lines, "line")}`),
    el("span", "label", "Program relationships"),
    el(
      "p",
      "",
      count(f.cohesion.links, "local reference") +
        " across " +
        count(f.cohesion.groups, "group") +
        ". " +
        count(f.local_imports.length, "local import") +
        ".",
    ),
    el("span", "label", "Declarations"),
  );
  if (state.files) side.prepend(button("Edit file", () => view.revise(f), "edit file-edit"));
  if (f.units)
    side.append(button("Browse all programs", () => view.programs.browsePrograms(f.path), "browse"));
  const blocks = el("div", "declarations");
  for (const u of f.declarations.slice(0, 100)) {
    const item = el("details", "entry");
    item.append(
      el("summary", "mono", `${u.name} · ${u.line}`),
      el("p", "", `${u.kind} · ${count(u.program_lines, "line")} · ${count(u.decisions, "decision")}`),
      el(
        "p",
        "",
        u.references.length ? `Uses ${u.references.join(", ")}` : "No local references identified.",
      ),
    );
    blocks.append(item);
  }
  if (f.units > 100)
    blocks.append(el("p", "", "Showing the first 100 units. See Programs for the full list."));
  if (!f.units) blocks.append(el("p", "", "No detected program code."));
  side.append(blocks);
  if (f.finding_count)
    side.append(
      button(
        `Review ${count(f.finding_count, "finding")}`,
        () => {
          switchTo("findings");
          state.path = f.path;
          refresh();
          $("review").scrollIntoView();
        },
        "link",
      ),
    );
}

function fileScope(f) {
  const item = el("details");
  const header = el("summary", "", `${f.path} · ${count(f.proofs_excluded, "proof")} excluded`);
  const lines = f.proof_ranges.map(([a, b]) => (a === b ? String(a) : `${a}–${b}`));
  item.append(
    header,
    el(
      "p",
      "",
      `${count(f.units, "program unit")} · ${count(f.embedded_excluded, "embedded region")} excluded`,
    ),
  );
  if (f.checks) item.append(el("p", "", count(f.checks, "#guard check")));
  if (f.unconfirmed_check_locations) {
    const positions = f.unconfirmed_check_locations.map(([line, column]) => `${line}:${column}`);
    item.append(el("p", "", `Evaluation unconfirmed at ${positions.join(", ")}`));
    item.open = true;
  }
  if (lines.length) item.append(el("p", "", `Excluded proof lines: ${lines.join(", ")}`));
  if (f.embedded_ranges.length) {
    const ranges = f.embedded_ranges.map(([a, b, c, d]) => `${a}:${b}–${c}:${d}`);
    item.append(el("p", "", `Embedded exclusions from start to exclusive end at ${ranges.join(", ")}`));
  }
  if (f.local_imports.length) item.append(el("p", "", `Local imports · ${f.local_imports.join(", ")}`));
  if (f.unknown_commands.length)
    item.append(el("p", "", `Unclassified or document starts: ${f.unknown_commands.join(", ")}`));
  if (f.compiler.version)
    item.append(
      el(
        "p",
        "",
        "Compiler classifications: " +
          f.compiler.classified_units +
          ". Unresolved information nodes: " +
          f.compiler.unclassified +
          ".",
      ),
    );
  return item;
}

function modulePaths(r) {
  const m = r.modules,
    box = el("section", "module-paths");
  box.id = "module-paths";
  box.tabIndex = -1;
  box.setAttribute("aria-label", "Module paths");
  box.append(
    el("h3", "", "Module paths"),
    el("p", "", `${count(m.local_edges, "direct local import")} between program files.`),
  );
  if (m.ambiguous_imports)
    box.append(el("p", "", `${count(m.ambiguous_imports, "ambiguous module name")} left unresolved.`));
  if (m.source_root_hints?.length)
    box.append(
      el(
        "p",
        "",
        "Check possible directories against your Lake project. Set --source-root for each library to resolve imports. Suggestions alone do not change scores.",
      ),
    );
  const groups = [
    ["Source directories", r.policy.source_roots],
    ["No selected paths under", m.unmatched_source_roots],
    ["Possible directories", m.source_root_hints],
  ];
  for (const [label, paths] of groups) {
    if (!paths?.length) continue;
    const line = el(paths.length > 6 ? "details" : "p");
    if (paths.length > 6) line.append(el("summary", "", `${label} · ${paths.length}`));
    else line.append(label);
    line.append(el("code", "screen-paths", JSON.stringify(paths, null, 2)));
    line.append(el("span", "print-only mono", JSON.stringify(paths)));
    box.append(line);
  }
  return box;
}

function scopeFiles(r) {
  if (!r.summary.unconfirmed_checks) return r.files;
  // Surface unresolved checks even in reports where only the first
  // hundred files are initially displayed.
  const pending = r.files.filter((f) => f.unconfirmed_check_locations);
  return pending.concat(r.files.filter((f) => !f.unconfirmed_check_locations));
}

function showScope() {
  const files = scopeFiles(state.report);
  state.current = null;
  const r = state.report,
    s = r.summary,
    box = $("coverage");
  box.replaceChildren(
    el("h2", "", "What was assessed"),
    el(
      "p",
      "",
      count(s.scored_files, "file") +
        " with program code out of " +
        s.files +
        ". " +
        count(s.proofs_excluded, "proof") +
        " and " +
        count(s.embedded_excluded, "embedded region") +
        " excluded before scoring. " +
        count(s.uncertain_regions, "ambiguous tactic region") +
        " skipped conservatively.",
    ),
    el(
      "p",
      "",
      r.mode === "source"
        ? "The source engine recognizes common declaration forms and proof syntax. It cannot infer every proposition, macro expansion or extension. Use the trusted Lean CLI on code you would build."
        : "This report records Lean elaboration. Metadata identifies proof-bearing declarations and terms where available. Recovery uses source heuristics.",
    ),
    el(
      "p",
      "",
      "Cohesion uses explicit local references. Implicit arguments, notation and re-exports can change the true dependency graph.",
    ),
  );
  if (s.files > 1 || r.policy.source_roots || view.hasModuleNotes(r)) box.append(modulePaths(r));
  box.append(
    view.pages.filePages(
      files,
      "scope",
      100,
      (file) => file.path,
      fileScope,
      (start, length, matches, search) => printContext(start, length, matches, search, []),
    ),
  );
}

function printCounts(start, length, matches, total, filtered) {
  const range = matches > 1 ? `${start + 1}–${start + length} of ${matches}` : String(matches);
  if (!filtered) return `${range} in report`;
  const selection = matches > 1 ? `${range} matching` : matches === 1 ? "1 match" : "0 matches";
  return `${selection} · ${total} in report`;
}

// Describe the rendered selection without copying free-form search text to paper.
function printContext(start, length, matches, search, filters) {
  const heading = state.view === "scope" ? "Scope · Files" : cap(state.view);
  const total =
    state.view === "programs"
      ? state.report.summary.units
      : state.view === "findings"
        ? state.report.findings.length
        : state.report.files.length;
  const labels = filters.filter((item) => item.value).map((item) => item.selectedOptions[0].textContent);
  if (search) labels.push("Search active");
  if (state.path) labels.push(`File · ${state.path}`);
  const counts = printCounts(start, length, matches, total, labels.length > 0);
  $("printContext").replaceChildren(el("h2", "", `${heading} · ${counts}`));
  if (labels.length) $("printContext").append(el("p", "", `Filters · ${labels.join(" · ")}`));
}

function visibleItems() {
  const q = $("search").value.trim().toLowerCase();
  if (state.view === "programs") return view.programs.visiblePrograms(q);
  if (state.view === "files") return state.report.files.filter((f) => f.path.toLowerCase().includes(q));
  const level = $("severity").value,
    dim = $("dimension").value,
    status = $("status").value;
  return state.report.findings.filter(
    (d) =>
      (!state.path || d.path === state.path) &&
      (!level || level === d.severity) &&
      (!dim || dim === d.dimension) &&
      (!status || status === d.state) &&
      (!q ||
        [d.path, d.declaration, d.title, d.rule, d.message, d.excerpt].join(" ").toLowerCase().includes(q)),
  );
}

function selectRow(i, selected, item, restore = null) {
  for (const b of $("items").children) b.setAttribute("aria-pressed", String(b === selected));
  state.selected = i;
  state.current = item;
  $("detail").replaceChildren();
  if (state.view === "files") showFile(item);
  else if (state.view === "programs") view.programs.showProgram(item, restore);
  else showFinding(item);
}

function row(item, index) {
  const b = button(
    "",
    (event) => {
      view.programs.clearTrail();
      selectRow(index, b, item);
      if (window.innerWidth <= 840 || (state.view === "programs" && event.detail === 0))
        view.programs.focusDetail();
    },
    "row",
  );
  const title = el("span");
  if (state.view === "files") {
    title.append(
      el("strong", "", item.path),
      el("span", "path", `${count(item.units, "unit")} · ${count(item.finding_count, "finding")}`),
    );
    b.append(
      title,
      el("span", "file-score", num(item.score.overall)),
      el("span", "dim", count(item.proofs_excluded, "proof")),
    );
  } else if (state.view === "programs") {
    view.programs.programRow(b, title, item);
  } else {
    const heading = el("span", "finding-heading");
    heading.append(el("strong", "", item.title));
    if (item.state === "new") heading.append(el("span", "chip", "New"));
    const location = el("span", "path finding-location");
    location.append(
      el("span", "file-ref", `${item.rule} · ${item.path}`),
      el("span", "coordinates", `:${item.line}:${item.column}`),
    );
    title.append(heading, location);
    b.append(title, tag(item.severity), el("span", "dim", cap(item.dimension)));
  }
  b.append(icon("arrow"));
  b.setAttribute("aria-pressed", "false");
  return b;
}

function noMatches(filtered) {
  const empty = el("div", "empty");
  const title = filtered
    ? "No matching results"
    : state.report.summary.units
      ? "No findings in scope"
      : "No program units detected";
  empty.append(
    el("h2", "", title),
    el(
      "p",
      "",
      filtered ? "Try clearing the current filters." : "See Scope for the evidence and exclusions.",
    ),
  );
  empty.append(
    button(filtered ? "Clear filters" : "View scope", () =>
      filtered ? switchTo(state.view) : switchTo("scope"),
    ),
  );
  $("items").append(empty);
}

const columns = {
  findings: { filters: ["dimension", "severity", "status"], labels: ["Finding", "Severity", "Dimension"] },
  programs: { filters: ["visibility"], labels: ["Program", "Visibility", "Decisions"] },
  files: { filters: [], labels: ["File", "Score", "Excluded"] },
};

function listContext(start, length, matches) {
  const search = $("search").value.trim();
  const { filters, labels } = columns[state.view];
  const controls = filters.map($);
  const filtered = Boolean(state.path || search || controls.some((x) => x.value));
  printContext(start, length, matches, search, controls);
  $("activePath").hidden = !state.path;
  $("activePath").textContent = state.path ? `File · ${state.path}` : "";
  $("reset").hidden = !filtered;
  $("reset").textContent = state.path ? "Clear file filter" : "Clear filters";
  $("listHead").replaceChildren(...labels.map((label, i) => el("span", i === 2 ? "dim" : "", label)));
  return filtered;
}

function drawList(selected = 0, restore = null) {
  if (state.view === "scope") return;
  const all = visibleItems();
  const start = state.page * pageSize;
  const entries = all.slice(start, start + pageSize);
  const filtered = listContext(start, entries.length, all.length);
  $("items").replaceChildren(...entries.map(row));
  $("results").classList.toggle("single", !entries.length);
  $("results").classList.toggle(
    "long-path",
    entries.some((item) => longPrintPath(item.path)),
  );
  $("detail").hidden = !entries.length;
  if (entries.length) selectRow(selected, $("items").children[selected], entries[selected], restore);
  else {
    state.current = null;
    noMatches(filtered);
  }
  view.pages.showPageNumber(Math.ceil(all.length / pageSize));
  $("prev").disabled = start === 0;
  $("next").disabled = start + entries.length >= all.length;
  $("showing").textContent = entries.length
    ? `${start + 1}–${start + entries.length} of ${all.length} ${state.view === "programs" && all.length === 1 ? "program" : state.view}`
    : "0 results";
}

function refresh() {
  view.programs.clearTrail();
  state.page = 0;
  for (const tile of $("dimensions").children) {
    tile.setAttribute("aria-pressed", String(tile.dataset.dimension === $("dimension").value));
  }
  drawList();
}

function switchTo(view) {
  state.view = view;
  state.path = "";
  for (const b of $("tabs").children) b.setAttribute("aria-pressed", String(b.dataset.view === view));
  for (const id of ["search", "severity", "dimension", "status", "visibility"]) $(id).value = "";
  $("panel").hidden = view === "scope";
  $("coverage").hidden = view !== "scope";
  $("severity").hidden = $("dimension").hidden = view !== "findings";
  $("status").hidden = view !== "findings" || !state.report.comparison;
  $("visibility").hidden = view !== "programs";
  $("search").placeholder = view === "programs" ? "Search programs or files" : `Search ${view}`;
  if (view === "scope") showScope();
  refresh();
}

function selectDimension(k) {
  const clear = $("dimension").value === k;
  if (state.view !== "findings") switchTo("findings");
  $("dimension").value = clear ? "" : k;
  refresh();
}

function goToFinding(index) {
  $("modal").close();
  switchTo("findings");
  state.page = Math.floor(index / pageSize);
  drawList();
  const rowIndex = index % pageSize;
  selectRow(rowIndex, $("items").children[rowIndex], state.report.findings[index]);
  $("detail").focus({ preventScroll: true });
  $("detail").scrollIntoView({ block: "nearest" });
}

Object.assign(view, { selectDimension, goToFinding });
