const view = {};
const $ = (id) => document.getElementById(id);
const boot = JSON.parse($("boot").textContent);
const dims = Object.keys(boot.report.score.dimensions);
const state = {
  report: boot.report,
  view: "findings",
  page: 0,
  selected: 0,
  files: null,
  folder: null,
  saved: null,
  previous: null,
  current: null,
  path: "",
};
const longPrintPath = (path) => path.length > 120;
const cap = (s) => s[0].toUpperCase() + s.slice(1);
const count = (n, noun) => `${n.toLocaleString("en-US")} ${noun}${n === 1 ? "" : "s"}`;
const num = (n) => (n === null ? "N/A" : String(n));

function el(tag, cls, text) {
  const node = document.createElement(tag);
  if (cls) node.className = cls;
  if (text !== undefined) node.textContent = text;
  return node;
}

function icon(name) {
  const ns = "http://www.w3.org/2000/svg";
  const svg = document.createElementNS(ns, "svg");
  const use = document.createElementNS(ns, "use");
  svg.setAttribute("aria-hidden", "true");
  use.setAttribute("href", `#i-${name}`);
  svg.append(use);
  return svg;
}

function button(text, action, cls) {
  const b = el("button", cls, text);
  b.type = "button";
  b.addEventListener("click", action);
  return b;
}

function tag(severity) {
  const t = el("span", `tag ${severity}`, cap(severity));
  t.prepend(icon(severity));
  return t;
}

function dialog(title) {
  $("modalTitle").textContent = title;
  $("body").replaceChildren();
  $("modal").showModal();
  $("modal").scrollTop = 0;
  return $("body");
}

function ruleBook(filter = "") {
  const box = dialog("Rulebook");
  if (state.saved && state.report.version !== boot.version)
    box.append(
      el(
        "p",
        "hint",
        `These rules use version ${boot.version}. The saved report used ${state.report.version}.`,
      ),
    );
  const input = el("input");
  input.type = "search";
  input.placeholder = `Search ${boot.rules.length} rules`;
  input.setAttribute("aria-label", "Search rulebook");
  input.value = filter;
  const list = el("div");
  function show() {
    const term = input.value.toLowerCase();
    list.replaceChildren();
    const rules = boot.rules.filter((r) => Object.values(r).join(" ").toLowerCase().includes(term));
    for (const r of rules) {
      const row = el("div", "entry");
      const line = el("div", "title-line");
      line.append(tag(r.severity), el("code", "", r.id), el("strong", "", r.title));
      row.append(
        line,
        el("p", "", r.trigger),
        el("p", "", r.advice),
        el("small", "desc", `${cap(r.dimension)} · ${r.confidence} confidence`),
      );
      list.append(row);
    }
    if (!rules.length) list.append(el("div", "empty", "No rules match this search."));
  }
  input.addEventListener("input", show);
  box.append(input, list);
  show();
  input.focus();
}

function scoringGrid(r) {
  const grid = el("div", "method-grid");
  for (const k of dims) {
    const cell = el("div");
    const title = el("div", "line");
    title.append(el("strong", "", cap(k)), " ", el("b", "", num(r.score.dimensions[k])));
    cell.append(
      title,
      el("small", "desc", `Weight ${r.policy.weights[k]} · Penalty ${r.score.penalties[k]}`),
    );
    grid.append(cell);
  }
  return grid;
}

// The v1 report reader checks the dotted version before using this field.
function legacyScoring(report) {
  return Number(report.version.split(".")[1]) < 14;
}

function roundingNote(report) {
  if (legacyScoring(report))
    return "This report keeps its original scores. Before version 1.14, floating-point rounding could change a score by one point at a half-point boundary.";
  return "Round deductions and the weighted mean to the nearest integer. Exact halves round to the even number, so a deduction of 0.5 rounds to 0 and 1.5 rounds to 2.";
}

function scoring() {
  const r = state.report;
  const box = dialog("How scoring works");
  const text = el("div", "prose");
  const cost = boot.costs;
  const conf = boot.confidence;
  const limits = Object.entries(r.gate.thresholds).map(([dim, value]) => `${cap(dim)} ${value}`);
  if (r.gate.minimum) limits.unshift(`Overall ${r.gate.minimum}`);
  if (state.saved) {
    text.append(
      el(
        "p",
        "hint",
        `Read-only report from version ${r.version}. The rulebook and scoring notes use version ${boot.version}.`,
      ),
    );
  }
  text.append(
    el("h3", "", "A weighted review score"),
    el(
      "p",
      "",
      "Every dimension starts at 100. The overall score is the rounded weighted mean. Files without program units have no score.",
    ),
    scoringGrid(r),
    el("h3", "", "Review gate"),
    el(
      "p",
      "",
      r.gate.fail_on === "never"
        ? "No severity threshold."
        : `Fail on ${r.comparison ? "new " : ""}findings at ${r.gate.fail_on} severity or higher.`,
    ),
    el("p", "", limits.length ? `Minimum scores · ${limits.join(" · ")}` : "No minimum scores."),
    el("h3", "", "What changes the score"),
    el(
      "p",
      "",
      "Each error adds " +
        cost.error +
        " penalty points, a warning " +
        cost.warning +
        " and an info item " +
        cost.info +
        ". High confidence counts in full, medium at " +
        conf.medium * 100 +
        "% and low at " +
        conf.low * 100 +
        "%.",
    ),
    el(
      "p",
      "",
      "Divide penalties by the larger of 1 or program units ÷ 5. Here that divisor is " +
        r.score.divisor +
        ". Subtract the rounded result, down to zero. An error caps its dimension at 55 and the overall score at 69.",
    ),
    el("p", "", roundingNote(r)),
    el("h3", "", "Reading the result"),
    el(
      "p",
      "",
      "A score can round to 100 with findings still open. If a gate fails, the score panel shows the failure. Otherwise it highlights the count at the highest severity present. A comparison can flag a new finding even when the score stays the same.",
    ),
    el("h3", "", "Scope and limits"),
    el(
      "p",
      "",
      "Recognized proofs do not affect the calculation. Source review uses heuristics. Trusted mode adds compiler evidence. Scores cannot establish intended behavior, safety or proof validity.",
    ),
  );
  box.append(text);
}

function metric(k, n) {
  const tile = button("", () => view.selectDimension(k), "metric");
  tile.dataset.dimension = k;
  tile.setAttribute("aria-label", `${cap(k)} ${num(n)}. Filter findings`);
  tile.setAttribute("aria-pressed", "false");
  const line = el("span", "line");
  line.append(el("span", "", cap(k)), " ", el("b", "", num(n)));
  const track = el("span", "track");
  const marker = el("i", n < 60 ? "low" : n < 80 ? "fair" : "");
  marker.style.width = `${n || 0}%`;
  track.append(marker);
  tile.append(line, track);
  return tile;
}

function overview() {
  const r = state.report,
    s = r.summary,
    n = r.score.overall;
  const trusted = r.mode === "trusted";
  fileHeading(r, s, trusted);
  drawScore(r, n);
  boundary(r, s, trusted);
  messages(r, s);
}

function fileHeading(r, s, trusted) {
  const path = r.files[0].path;
  const title = r.files.length === 1 ? path : "Project assessment";
  $("name").textContent = title;
  $("name").classList.toggle("long-path", longPrintPath(title));
  document.title = `${title} · Lean Code Assesser`;
  const mode = trusted ? "compiler review" : "source review";
  $("mode").textContent = state.saved ? `Saved ${mode}` : trusted ? "Trusted Lean review" : "Source review";
  $("sample").hidden = !boot.interactive || state.files !== null || Boolean(state.saved);
  $("saved").hidden = !state.saved;
  $("revise").hidden = !boot.interactive || !state.files;
  $("start").classList.toggle("primary", !state.files);
  $("privacy").textContent = boot.interactive ? "Local only" : "Offline report";
  $("summary").textContent = [
    count(s.files, "file"),
    count(s.units, "program unit"),
    count(s.program_lines, "program line"),
  ].join("   ·   ");
}

function scoreStatus(r) {
  if (!r.gate.passed) return ["critical", "Gate failed"];
  const { error, warning, info } = r.score.severity;
  if (error) return ["critical", count(error, "error")];
  if (warning) return ["warning", count(warning, "warning")];
  if (info) return ["neutral", count(info, "info item")];
  if (r.summary.unconfirmed_checks) return ["warning", "Check evaluation unconfirmed"];
  if (r.score.overall === null) return ["neutral", r.summary.checks ? "Checks only" : "No program code"];
  return ["clear", "No findings"];
}

function drawScore(r, n) {
  const [tone, label] = scoreStatus(r);
  $("total").nextElementSibling.hidden = n === null;
  $("total").textContent = num(n);
  $("arc").setAttribute("stroke-dasharray", `${n || 0} 100`);
  $("level").closest(".score").dataset.tone = tone;
  $("level").textContent = label;
  $("dimensions").replaceChildren(...dims.map((k) => metric(k, r.score.dimensions[k])));
}

function boundary(r, s, trusted) {
  $("boundary").textContent =
    count(s.proofs_excluded, "proof") +
    " excluded" +
    (s.embedded_excluded ? ` · ${count(s.embedded_excluded, "embedded region")} excluded` : "") +
    (trusted
      ? ` · Lean ${r.files[0].compiler.version} compiler evidence`
      : " · Source heuristics only. No code executed.");
  if (s.checks) {
    const scope = trusted ? "Only reported failures are shown." : "Checks were not run.";
    $("boundary").textContent += ` · ${count(s.checks, "#guard check")}. ${scope}`;
  }
  $("countFindings").textContent = s.findings.toLocaleString();
  $("countFiles").textContent = s.files.toLocaleString();
  $("version").textContent = `Lean Code Assesser ${r.version}`;
  $("printVersion").textContent = `Assessment v${r.version}`;
  $("tally").replaceChildren(
    ...Object.entries(r.score.severity).map(([k, v]) =>
      el("span", k, k === "info" ? `${v} info` : count(v, k)),
    ),
  );
}

function hasModuleNotes({ modules: m }) {
  return Boolean(m.source_root_hints?.length || m.unmatched_source_roots?.length || m.ambiguous_imports);
}

function reviewModulePaths() {
  $("inspect").click();
  const panel = $("module-paths");
  panel.focus({ preventScroll: true });
  panel.scrollIntoView({ block: "start" });
}

function messages(r, s) {
  const notices = $("notices");
  notices.replaceChildren();
  const c = r.comparison;
  if (state.saved)
    notices.append(
      el(
        "p",
        "saved-note",
        `Saved with version ${r.version}. Results are shown as recorded. Check the source of this report before relying on it.`,
      ),
    );
  for (const reason of r.gate.reasons) notices.append(el("p", "failed", `Gate failed · ${reason}`));
  if (s.unconfirmed_checks) {
    const note = el(
      "p",
      "",
      `Evaluation unconfirmed for ${count(s.unconfirmed_checks, "#guard check")} with local recursion. Lean left a value unresolved. Move the helper to a separate def and rerun Lean. `,
    );
    note.append(button("See locations in Scope", () => $("inspect").click(), "link"));
    notices.append(note);
  }
  if (c) notices.append(view.changeSummary(c, !r.gate.passed));
  if (r.policy.ignore.length) notices.append(el("p", "", `Ignored rules · ${r.policy.ignore.join(", ")}`));
  if (hasModuleNotes(r)) {
    const note = el("p", "", "Check module paths before relying on the import graph and proof exclusions. ");
    note.append(button("Review paths", reviewModulePaths, "link"));
    notices.append(note);
  }
  if (s.unknown_commands)
    notices.append(
      el("p", "", "Some commands or documentation sections were outside scope. Review coverage for details."),
    );
}

Object.assign(view, { ruleBook, scoring, overview, hasModuleNotes });
