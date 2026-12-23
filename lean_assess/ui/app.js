async function post(route, files, previous = null) {
  if (!boot.interactive) throw new Error("This report is offline.");
  const data = JSON.stringify(previous ? { files, previous } : { files });
  if (new Blob([data]).size > 2 * 1024 * 1024)
    throw new Error(
      "This request exceeds 2 MiB including prior findings. Use the CLI for larger assessments.",
    );
  const response = await fetch(route, {
    method: "POST",
    headers: { "Content-Type": "application/json", "X-Lean-Assess": "source" },
    body: data,
  });
  if (!response.ok) throw new Error(await response.text());
  return response;
}

function download(blob, name, filename = `lean-assessment.${name}`) {
  const link = el("a");
  link.href = URL.createObjectURL(blob);
  link.download = filename;
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
}

function sourceMenu(box, option) {
  const section = el("div", "source-save");
  section.append(
    el("h3", "", "Working copy"),
    el(
      "p",
      "hint",
      "The last assessed code includes comments, literals and proofs. Keep this download private.",
    ),
  );
  box.append(section);
  const files = state.files;
  const sources = Object.values(files);
  if (sources.length === 1) {
    option("Download Lean file", () => {
      const blob = new Blob(sources, { type: "text/plain;charset=utf-8" });
      download(blob, "lean", "LeanWorkingCopy.lean");
    });
  } else {
    option(`Download ${count(sources.length, "Lean file")} (.zip)`, async () => {
      const response = await post("/source.zip", files);
      download(await response.blob(), "zip", "LeanWorkingCopy.zip");
    });
  }
}

function exportMenu() {
  const box = dialog("Export assessment");
  const problem = el("p", "problem");
  box.append(
    el(
      "p",
      "hint",
      state.saved
        ? "JSON keeps the original saved report, including all findings and excerpts."
        : "JSON and HTML include all findings, file labels and program excerpts, regardless of filters.",
    ),
    el("p", "hint", "Print includes this page of results, the selected detail and any expanded entries."),
  );
  function option(text, action) {
    const b = button(
      text,
      async () => {
        try {
          b.disabled = true;
          await action();
          if (box.contains(b)) $("modal").close();
        } catch (e) {
          problem.textContent = e.message;
        } finally {
          b.disabled = false;
        }
      },
      "export-item",
    );
    b.append(icon("export"));
    box.append(b);
  }
  option("JSON report", () => {
    download(
      state.saved || new Blob([JSON.stringify(state.report, null, 2)], { type: "application/json" }),
      "json",
    );
  });
  if (boot.interactive && !state.saved) {
    option("Interactive HTML report", async () => {
      const response = state.files
        ? await post("/report", state.files, state.previous)
        : await fetch("/sample");
      if (!response.ok) throw new Error("Could not export this report.");
      download(await response.blob(), "html");
    });
  }
  option("Print current view", () => {
    $("modal").close();
    window.print();
  });
  if (boot.interactive && state.files) sourceMenu(box, option);
  box.append(problem);
}

async function decodeSource(file) {
  const raw = await file.arrayBuffer();
  let text;
  try {
    text = new TextDecoder("utf-8", { fatal: true }).decode(raw);
  } catch {
    throw new Error("Save the file as UTF-8 and choose it again.");
  }
  if (!text.trim() || text.includes("\0")) {
    throw new Error("Choose nonempty Lean text files without NUL characters.");
  }
  return text;
}

async function readFiles(list) {
  if (!list.length || list.length > 100) throw new Error("Select between 1 and 100 Lean files.");
  const files = Object.create(null);
  let bytes = 0;
  for (const file of list) {
    if (!file.name.endsWith(".lean")) throw new Error("Choose only .lean files.");
    if (Array.from(file.name).length > 240) throw new Error("Use a filename of 240 characters or fewer.");
    if (file.name in files) throw new Error("Duplicate file name. Use the CLI for nested directories.");
    bytes += file.size;
    if (bytes > 2 * 1024 * 1024)
      throw new Error(
        "This request exceeds 2 MiB including prior findings. Use the CLI for larger assessments.",
      );
    files[file.name] = await decodeSource(file);
  }
  return files;
}

function picker(input, load) {
  const zone = button("Choose or drop .lean files", () => input.click(), "picker");
  zone.prepend(icon("file"));
  zone.addEventListener("dragover", (e) => {
    e.preventDefault();
    zone.classList.add("active");
  });
  zone.addEventListener("dragleave", () => zone.classList.remove("active"));
  zone.addEventListener("drop", (e) => {
    e.preventDefault();
    zone.classList.remove("active");
    load(e.dataTransfer.files);
  });
  return zone;
}

class ReviewInput {
  constructor(box, revising = false, finding = null) {
    this.box = box;
    this.generation = 0;
    this.revising = revising;
    this.error = el("p", "problem");
    this.error.setAttribute("role", "alert");
    this.action = revising ? "Compare revision" : "Assess code";
    this.submit = button(this.action, () => this.run(), "primary");
    this.input = el("input");
    this.input.type = "file";
    this.input.multiple = true;
    this.input.accept = ".lean";
    this.input.hidden = true;
    this.input.addEventListener("change", () => this.load(this.input.files));
    const buttons = el("div", "buttons");
    const cancel = button("Cancel", () => $("modal").close(), "link");
    buttons.append(revising ? cancel : button("Clear", () => this.clear(), "link"), this.submit);
    if (revising) {
      box.append(
        el(
          "p",
          "desc",
          "Compare all files with your last assessment. Edits stay in this tab and leave the originals on disk unchanged.",
        ),
      );
    } else {
      box.append(
        el("p", "desc", "Code stays on this machine. Source review never executes your program."),
        this.input,
        picker(this.input, (list) => this.load(list)),
      );
    }
    this.editor = new view.SourceEditor(box);
    box.append(this.error, buttons);
    if (revising) this.editor.populate(state.files, finding);
  }

  active(id) {
    return id === this.generation && this.box.contains(this.submit) && $("modal").open;
  }

  busy(loading, label = this.action) {
    this.editor.chooser.disabled = this.editor.code.readOnly = this.submit.disabled = loading;
    this.submit.textContent = label;
  }

  clear() {
    this.generation++;
    this.busy(false);
    this.input.value = this.error.textContent = "";
    this.editor.populate(null);
  }

  async load(list) {
    const id = ++this.generation;
    this.busy(true);
    this.error.textContent = "";
    try {
      const selected = await readFiles(Array.from(list));
      if (this.active(id)) this.editor.populate(selected);
    } catch (e) {
      if (this.active(id))
        this.error.textContent = e.message + (this.editor.files ? " Previous selection kept." : "");
    } finally {
      if (this.active(id)) {
        this.input.value = "";
        this.busy(false);
      }
    }
  }

  async run() {
    const id = ++this.generation;
    this.error.textContent = "";
    try {
      const batch = this.editor.batch();
      const previous = this.revising ? view.previousReview(state.report) : null;
      this.busy(true, "Assessing…");
      const response = await post("/assess", batch, previous);
      const report = await response.json();
      if (!this.active(id)) return;
      displayReview(report, batch, previous, null);
    } catch (e) {
      if (this.active(id)) this.error.textContent = e.message;
    } finally {
      if (this.active(id)) this.busy(false);
    }
  }
}

function displayReview(report, files, previous, saved) {
  Object.assign(state, { report, files, previous, saved, current: null });
  $("coverage").replaceChildren();
  $("detail").replaceChildren();
  $("modal").close();
  view.overview();
  switchTo("findings");
  window.scrollTo(0, 0);
  $("name").focus({ preventScroll: true });
}

function openReport() {
  if (!boot.interactive) return;
  const box = dialog("Open a saved report");
  const input = el("input");
  input.type = "file";
  input.accept = ".json,application/json";
  input.hidden = true;
  const choose = button("Choose JSON report", () => input.click(), "picker");
  choose.prepend(icon("file"));
  const status = el("p", "problem");
  status.setAttribute("role", "alert");
  const hint = el(
    "p",
    "desc",
    "Open a Lean Code Assesser JSON file up to 64 MiB. The file stays in this tab. You can review and export it without the original code.",
  );
  box.append(hint);
  if (state.files)
    box.append(
      el(
        "p",
        "edit-note",
        "Opening a report replaces this assessment. Export your working copy first to keep your edits.",
      ),
    );
  box.append(choose, input, status);
  const active = () => $("modal").open && box.contains(input);
  input.addEventListener("change", async () => {
    const file = input.files[0];
    if (!file || choose.disabled) return;
    choose.disabled = true;
    choose.textContent = "Checking report…";
    status.textContent = "";
    try {
      const result = await view.readReport(file, active);
      if (result && active()) displayReview(result.report, null, null, result.data);
    } catch (error) {
      if (active()) status.textContent = `${error.message} Current review kept.`;
    } finally {
      if (active()) {
        input.value = "";
        choose.replaceChildren(icon("file"), "Choose JSON report");
        choose.disabled = false;
        choose.focus();
      }
    }
  });
}

function newReview() {
  return new ReviewInput(dialog("New assessment"));
}

view.revise = (finding = null) => {
  if (boot.interactive && state.files) return new ReviewInput(dialog("Revise code"), true, finding);
};
$("revise").onclick = () => view.revise(state.current);

$("close").onclick = () => $("modal").close();
$("modal").addEventListener("keydown", (e) => {
  if (e.key === "Escape") {
    e.preventDefault();
    $("modal").close();
  }
});
$("modal").addEventListener("close", () => {
  if (!$("modal").open) $("body").replaceChildren();
});
$("openReport").hidden = !boot.interactive;
$("openReport").onclick = openReport;
$("start").hidden = !boot.interactive;
$("start").onclick = newReview;
$("export").onclick = exportMenu;
$("showRules").onclick = () => view.ruleBook();
$("scoreDetail").onclick = $("showMethod").onclick = view.scoring;
$("inspect").onclick = () => {
  switchTo("scope");
  $("review").scrollIntoView();
};
for (const tab of $("tabs").children) {
  tab.onclick = () => {
    if (state.view !== tab.dataset.view) switchTo(tab.dataset.view);
  };
}
for (const k of dims) $("dimension").add(new Option(cap(k), k));
for (const id of ["search", "severity", "dimension", "status"]) $(id).addEventListener("input", refresh);
$("reset").onclick = () => {
  if (!state.path) return switchTo(state.view);
  state.path = "";
  refresh();
};
$("prev").onclick = () => {
  state.page--;
  drawList();
};
$("next").onclick = () => {
  state.page++;
  drawList();
};
view.overview();
switchTo("findings");
