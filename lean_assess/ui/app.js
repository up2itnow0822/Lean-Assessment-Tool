async function post(route, files) {
  if (!boot.interactive) throw new Error("This report is offline.");
  const data = JSON.stringify({files});
  if (new Blob([data]).size>2*1024*1024) throw new Error("Use the CLI for inputs above 2 MiB.");
  const response = await fetch(route,{
    method:"POST", headers:{"Content-Type":"application/json","X-Lean-Assess":"source"}, body:data
  });
  if (!response.ok) throw new Error(await response.text());
  return response;
}

function download(blob, name) {
  const link = el("a");
  link.href = URL.createObjectURL(blob);
  link.download = "lean-assessment." + name;
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
}

function exportMenu() {
  const box = dialog("Export assessment");
  const problem = el("p","problem");
  box.append(el("p","hint","Exports include all findings, file labels and program excerpts, regardless of the current filters."));
  function option(text,action) {
    const b = button(text,async () => {
      try {
        b.disabled = true;
        await action();
        $("modal").close();
      } catch (e) {
        problem.textContent = e.message;
      } finally {
        b.disabled = false;
      }
    }, "export-item");
    b.append(icon("export"));
    box.append(b);
  }
  option("JSON report", () => {
    download(new Blob([JSON.stringify(state.report,null,2)],{type:"application/json"}),"json");
  });
  if (boot.interactive) {
    option("Interactive HTML report", async () => {
      const response = state.files ? await post("/report",state.files) : await fetch("/sample");
      if (!response.ok) throw new Error("Could not export this report.");
      download(await response.blob(),"html");
    });
  }
  option("Print current view", () => {
    $("modal").close();
    window.print();
  });
  box.append(problem);
}

async function readFiles(list) {
  if (!list.length || list.length>100) throw new Error("Select between 1 and 100 Lean files.");
  const files = Object.create(null);
  let bytes = 0;
  for (const file of list) {
    if (!file.name.endsWith(".lean")) throw new Error("Choose only .lean files.");
    if (file.name in files) throw new Error("Duplicate file name. Use the CLI for nested directories.");
    bytes += file.size;
    if (bytes>2*1024*1024) throw new Error("Use the CLI for inputs above 2 MiB.");
    files[file.name] = new TextDecoder("utf-8",{fatal:true}).decode(await file.arrayBuffer());
  }
  return files;
}

function picker(input, load) {
  const zone = button("Choose or drop .lean files", () => input.click(), "picker");
  zone.prepend(icon("file"));
  zone.addEventListener("dragover", e => {
    e.preventDefault();
    zone.classList.add("active");
  });
  zone.addEventListener("dragleave", () => zone.classList.remove("active"));
  zone.addEventListener("drop", e => {
    e.preventDefault();
    zone.classList.remove("active");
    load(e.dataTransfer.files);
  });
  return zone;
}

function newReview() {
  const box = dialog("New assessment");
  const code = el("textarea");
  code.placeholder = "Paste Lean 4 code here…";
  code.setAttribute("aria-label","Lean source");
  code.spellcheck = false;
  const input = el("input");
  input.type = "file";
  input.multiple = true;
  input.accept = ".lean";
  input.hidden = true;
  const notice = el("p","hint","Or paste a program");
  const error = el("p","problem");
  error.setAttribute("role","alert");
  const submit = button("Assess code", run, "primary");
  const clear = button("Clear", () => {
    code.disabled = false;
    code.value = input.value = notice.textContent = error.textContent = "";
    files = null;
    code.focus();
  }, "link");
  let files = null;
  async function load(list) {
    submit.disabled = true;
    error.textContent = "";
    try {
      files = await readFiles(list);
      code.value = Object.keys(files).length===1 ? Object.values(files)[0] : "";
      code.disabled = !code.value;
      notice.textContent = Object.keys(files).join(", ");
    } catch (e) {
      files = null;
      code.disabled = false;
      notice.textContent = "";
      error.textContent = e.message;
    } finally {
      submit.disabled = false;
    }
  }
  async function run() {
    if (!files && !code.value.trim()) {
      error.textContent = "Paste a Lean program or choose at least one file.";
      return;
    }
    const batch = files || {"Input.lean":code.value};
    if (!code.disabled) batch[Object.keys(batch)[0]]=code.value;
    submit.disabled = true;
    submit.textContent = "Assessing…";
    try {
      const response = await post("/assess",batch);
      const report = await response.json();
      if (!box.contains(submit) || !$("modal").open) return;
      state.files = batch;
      state.report = report;
      $("modal").close();
      overview();
      switchTo("findings");
      window.scrollTo(0,0);
    } catch (e) {
      error.textContent = e.message;
    } finally {
      submit.disabled = false;
      submit.textContent = "Assess code";
    }
  }
  input.addEventListener("change", () => load(input.files));
  const buttons = el("div","buttons");
  buttons.append(clear, submit);
  box.append(el("p","desc","Code stays on this machine. Source review never executes your program."),
    input, picker(input,load), notice, code, error, buttons);
  code.focus();
}

$("close").onclick = () => $("modal").close();
$("modal").addEventListener("keydown", e => {
  if (e.key === "Escape") {
    e.preventDefault();
    $("modal").close();
  }
});
$("modal").addEventListener("close", () => $("body").replaceChildren());
$("start").hidden = !boot.interactive;
$("start").onclick = newReview;
$("export").onclick = exportMenu;
$("showRules").onclick = () => ruleBook();
$("scoreDetail").onclick = $("showMethod").onclick = scoring;
$("inspect").onclick = () => {
  switchTo("scope");
  $("review").scrollIntoView();
};
for (const tab of $("tabs").children) tab.onclick = () => switchTo(tab.dataset.view);
for (const k of dims) $("dimension").add(new Option(cap(k),k));
for (const id of ["search","severity","dimension","status"]) $(id).addEventListener("input",refresh);
$("reset").onclick = () => switchTo(state.view);
$("prev").onclick = () => { state.page--; drawList(); };
$("next").onclick = () => { state.page++; drawList(); };
overview();
switchTo("findings");
