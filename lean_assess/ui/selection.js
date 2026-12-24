// Folder selection is explicit. Only eligible files inside that folder reach the text reader.
function pathKey(name) {
  // Match the ZIP check for case mappings that expand a letter into combining marks.
  return name.normalize("NFKD").toLowerCase().toUpperCase().normalize("NFKC");
}

function projectLabel(file, root, skip) {
  if (!file.name.endsWith(".lean")) return null;
  const [folder, ...parts] = file.webkitRelativePath.split("/");
  if (!root || root !== folder || !parts.length || parts.at(-1) !== file.name) {
    throw new Error("The browser did not supply a single project folder. Choose the folder again.");
  }
  const keys = parts.map(pathKey);
  if (keys.some((k) => k === "." || k === ".." || !k))
    throw new Error("Choose a folder with valid relative paths.");
  if (keys.some((k) => k.startsWith(".") || skip.has(k))) return null;
  return parts.join("/");
}

// A newer browser can recognize letters the local server cannot safely compare.
// After an odd number of boundaries the character is in an unassigned interval.
function unassignedOnServer(character) {
  const code = character.codePointAt(0);
  const edges = boot.unassigned;
  let lo = 0;
  let hi = edges.length;
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (edges[mid] <= code) lo = mid + 1;
    else hi = mid;
  }
  return lo % 2 === 1;
}

function portableComponent(part) {
  if (Array.from(part).some(unassignedOnServer))
    throw new Error("Unsupported Unicode in a source path. Rename it or use the CLI.");
  const device = /^(?:CON|CONIN\$|CONOUT\$|PRN|AUX|NUL|COM[0-9]|LPT[0-9]) *(?:\.|$)/;
  const key = pathKey(part);
  if (
    /(^[-. ]|[. ]$|[\\/:*?"<>|\p{Cc}\p{Cf}\p{Cs}\p{Cn}\p{Zl}\p{Zp}])/u.test(key) ||
    device.test(key) ||
    new Blob([part]).size > 255
  ) {
    throw new Error("Use portable file and folder names, or review this project with the CLI.");
  }
  return key;
}

function checkProjectLabel(name, used) {
  const parts = name.split("/");
  let prefix = "";
  for (const [i, part] of parts.entries()) {
    const key = portableComponent(part);
    prefix += `/${key}`;
    const leaf = i === parts.length - 1;
    if (used.has(prefix) && (leaf || used.get(prefix) !== part))
      throw new Error("File or folder names overlap. Choose distinct names, including letter case.");
    used.set(prefix, leaf ? null : part);
  }
}

function validateSourceName(name, entries) {
  if (!name.endsWith(".lean")) throw new Error("Choose only .lean files.");
  if (Array.from(name).length > 240) throw new Error("Use paths of 240 characters or fewer.");
  if (entries.has(name)) throw new Error("Duplicate file name. Choose a project folder or use the CLI.");
}

function sourceEntries(list, project) {
  const entries = new Map();
  const used = new Map();
  const skip = new Set(boot.skipDirectories.map(pathKey));
  const root = list[0]?.webkitRelativePath?.split("/")[0];
  let bytes = 0;
  for (const file of list) {
    const name = project ? projectLabel(file, root, skip) : file.name;
    if (name === null) continue;
    validateSourceName(name, entries);
    if (project) checkProjectLabel(name, used);
    if (entries.size === 100)
      throw new Error("Select up to 100 Lean files. Use the CLI for larger projects.");
    bytes += file.size;
    if (bytes > 2 * 1024 * 1024)
      throw new Error("This selection exceeds 2 MiB. Use the CLI for larger projects.");
    entries.set(name, file);
  }
  if (!entries.size) throw new Error("No .lean files selected. Hidden and generated entries are skipped.");
  return entries;
}

async function decodeSource(file, project) {
  const raw = await file.arrayBuffer();
  let text;
  try {
    text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: project }).decode(raw);
  } catch {
    throw new Error("Save the file as UTF-8 and choose it again.");
  }
  if (text.includes("\0")) throw new Error("Choose text files without NUL characters.");
  if (!project && !text.trim()) throw new Error("Choose nonempty Lean text files without NUL characters.");
  return text;
}

async function readSources(list, project) {
  const entries = sourceEntries(list, project);
  const files = Object.create(null);
  const folder = project ? { skipped: list.length - entries.size } : null;
  const names = project ? Array.from(entries.keys()).sort() : entries.keys();
  for (const name of names) files[name] = await decodeSource(entries.get(name), project);
  requestData(files, null, folder);
  return { files, folder };
}

function fileDropZone(open, load) {
  const zone = button("Choose or drop .lean files", () => open(false), "picker");
  zone.prepend(icon("file"));
  zone.addEventListener("dragover", (e) => {
    e.preventDefault();
    zone.classList.add("active");
  });
  zone.addEventListener("dragleave", () => zone.classList.remove("active"));
  zone.addEventListener("drop", (e) => {
    e.preventDefault();
    zone.classList.remove("active");
    load(e.dataTransfer.files, false);
  });
  return zone;
}

function sourcePicker(box, load) {
  const input = el("input");
  input.type = "file";
  input.hidden = true;
  input.multiple = true;
  function prepare(project = false) {
    input.value = "";
    input.accept = project ? "" : ".lean";
    input.toggleAttribute("webkitdirectory", project);
  }
  function open(project) {
    prepare(project);
    input.click();
  }
  prepare();
  input.addEventListener("change", () => {
    if (input.files.length) load(input.files, input.hasAttribute("webkitdirectory"));
    prepare();
  });
  input.addEventListener("cancel", () => prepare());
  const choices = el("div", "source-pickers");
  choices.append(fileDropZone(open, load));
  box.append(input, choices);
  if ("webkitdirectory" in input && "webkitRelativePath" in File.prototype) {
    const buttonFolder = button("Choose project folder", () => open(true), "picker");
    buttonFolder.prepend(icon("folder"));
    choices.append(buttonFolder);
    box.append(
      el(
        "p",
        "source-help",
        "Folders skip hidden items, node_modules and __pycache__. Choose up to 100 Lean files within 2 MiB.",
      ),
    );
  }
}

Object.assign(view, { readSources, sourcePicker });
