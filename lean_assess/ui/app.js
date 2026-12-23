async function post(route, files) {
  if (!boot.interactive) throw new Error("This report is offline.");
  const data = JSON.stringify({ files });
  if (new Blob([data]).size > 2 * 1024 * 1024) throw new Error("Use the CLI for inputs above 2 MiB.");
  const response = await fetch(route, {
    method: "POST",
    headers: { "Content-Type": "application/json", "X-Lean-Assess": "source" },
    body: data,
  });
  if (!response.ok) throw new Error(await response.text());
  return response;
}

function download(blob, name) {
  const link = el("a");
  link.href = URL.createObjectURL(blob);
  link.download = `lean-assessment.${name}`;
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
}

function exportMenu() {
  const box = dialog("Export assessment");
  const problem = el("p", "problem");
  box.append(
    el(
      "p",
      "hint",
      "Exports include all findings, file labels and program excerpts, regardless of the current filters.",
    ),
  );
  function option(text, action) {
    const b = button(
      text,
      async () => {
        try {
          b.disabled = true;
          await action();
          $("modal").close();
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
    download(new Blob([JSON.stringify(state.report, null, 2)], { type: "application/json" }), "json");
  });
  if (boot.interactive) {
    option("Interactive HTML report", async () => {
      const response = state.files ? await post("/report", state.files) : await fetch("/sample");
      if (!response.ok) throw new Error("Could not export this report.");
      download(await response.blob(), "html");
    });
  }
  option("Print current view", () => {
    $("modal").close();
    window.print();
  });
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
    if (bytes > 2 * 1024 * 1024) throw new Error("Use the CLI for inputs above 2 MiB.");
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
  constructor(box) {
    this.box = box;
    this.generation = 0;
    this.files = null;
    this.code = el("textarea");
    this.code.placeholder = "Paste Lean 4 code here…";
    this.code.setAttribute("aria-label", "Lean source");
    this.code.spellcheck = false;
    this.input = el("input");
    this.input.type = "file";
    this.input.multiple = true;
    this.input.accept = ".lean";
    this.input.hidden = true;
    this.notice = el("p", "hint", "Or paste a program");
    this.error = el("p", "problem");
    this.error.setAttribute("role", "alert");
    this.submit = button("Assess code", () => this.run(), "primary");
    const clear = button("Clear", () => this.clear(), "link");
    this.input.addEventListener("change", () => this.load(this.input.files));
    const buttons = el("div", "buttons");
    buttons.append(clear, this.submit);
    box.append(
      el("p", "desc", "Code stays on this machine. Source review never executes your program."),
      this.input,
      picker(this.input, (list) => this.load(list)),
      this.notice,
      this.code,
      this.error,
      buttons,
    );
    this.code.focus();
  }

  active(id) {
    return id === this.generation && this.box.contains(this.submit) && $("modal").open;
  }

  busy(loading, label = "Assess code") {
    this.code.readOnly = this.submit.disabled = loading;
    this.submit.textContent = label;
  }

  clear() {
    this.generation++;
    this.busy(false);
    this.code.disabled = false;
    this.code.value = this.input.value = this.error.textContent = "";
    this.notice.textContent = "Or paste a program";
    this.files = null;
    this.code.focus();
  }

  async load(list) {
    const id = ++this.generation;
    this.busy(true);
    this.error.textContent = "";
    try {
      const selected = await readFiles(Array.from(list));
      if (!this.active(id)) return;
      this.files = selected;
      this.code.disabled = Object.keys(selected).length !== 1;
      this.code.value = this.code.disabled ? "" : Object.values(selected)[0];
      this.notice.textContent = Object.keys(selected).join(", ");
    } catch (e) {
      if (this.active(id))
        this.error.textContent = e.message + (this.files ? " Previous selection kept." : "");
    } finally {
      if (this.active(id)) {
        this.input.value = "";
        this.busy(false);
      }
    }
  }

  async run() {
    if (!this.code.disabled && !this.code.value.trim()) {
      this.error.textContent = "Paste a Lean program or choose at least one file.";
      return;
    }
    const id = ++this.generation;
    const batch = this.files ? { ...this.files } : { "Input.lean": this.code.value };
    if (!this.code.disabled) batch[Object.keys(batch)[0]] = this.code.value;
    this.busy(true, "Assessing…");
    try {
      const response = await post("/assess", batch);
      const report = await response.json();
      if (!this.active(id)) return;
      state.files = batch;
      state.report = report;
      $("modal").close();
      view.overview();
      switchTo("findings");
      window.scrollTo(0, 0);
    } catch (e) {
      if (this.active(id)) this.error.textContent = e.message;
    } finally {
      if (this.active(id)) this.busy(false);
    }
  }
}

function newReview() {
  return new ReviewInput(dialog("New assessment"));
}

$("close").onclick = () => $("modal").close();
$("modal").addEventListener("keydown", (e) => {
  if (e.key === "Escape") {
    e.preventDefault();
    $("modal").close();
  }
});
$("modal").addEventListener("close", () => $("body").replaceChildren());
$("start").hidden = !boot.interactive;
$("start").onclick = newReview;
$("export").onclick = exportMenu;
$("showRules").onclick = () => view.ruleBook();
$("scoreDetail").onclick = $("showMethod").onclick = view.scoring;
$("inspect").onclick = () => {
  switchTo("scope");
  $("review").scrollIntoView();
};
for (const tab of $("tabs").children) tab.onclick = () => switchTo(tab.dataset.view);
for (const k of dims) $("dimension").add(new Option(cap(k), k));
for (const id of ["search", "severity", "dimension", "status"]) $(id).addEventListener("input", refresh);
$("reset").onclick = () => switchTo(state.view);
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
