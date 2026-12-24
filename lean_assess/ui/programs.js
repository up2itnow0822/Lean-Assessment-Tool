// Build only on demand. Keep navigation and reverse edges out of the original report.
const programCache = new WeakMap();
const programTrail = [];

// Match identifiers.canonical, including in saved reports predating this viewer.
// Quoted periods are literal characters inside a single Lean name component.
function programKey(name) {
  return name.replace(/«([^«».]+)»/gu, "$1");
}

function indexPrograms(report) {
  if (programCache.has(report)) return programCache.get(report);
  const all = [];
  for (const file of report.files) {
    const byName = new Map();
    const entries = file.declarations.map((unit, position) => {
      const unnamed = unit.name.startsWith("<");
      const entry = {
        unit,
        position,
        path: file.path,
        line: unit.line,
        column: 1,
        end_column: 1,
        visibility: unnamed ? "unnamed" : unit.public ? "public" : "internal",
        uses: [],
        callers: [],
      };
      all.push(entry);
      if (!unnamed) {
        const key = programKey(unit.name);
        byName.set(key, byName.has(key) ? null : entry);
      }
      return entry;
    });
    for (const entry of entries) {
      entry.repeated = byName.get(programKey(entry.unit.name)) === null;
      for (const ref of entry.unit.references) {
        const target = byName.get(programKey(ref));
        entry.uses.push({ name: ref, target });
        if (target) target.callers.push({ name: entry.unit.name, target: entry });
      }
    }
  }
  programCache.set(report, all);
  return all;
}

function visiblePrograms(query) {
  const visibility = $("visibility").value;
  const paths = new Set();
  if (query) {
    for (const file of state.report.files) {
      if (file.path.toLowerCase().includes(query)) paths.add(file.path);
    }
  }
  return indexPrograms(state.report).filter(
    (item) =>
      (!state.path || state.path === item.path) &&
      (!visibility || visibility === item.visibility) &&
      (!query || paths.has(item.path) || item.unit.name.toLowerCase().includes(query)),
  );
}

function programRow(button, heading, item) {
  const u = item.unit;
  const location = el("span", "path finding-location");
  location.append(el("span", "file-ref", item.path), el("span", "coordinates", `:${u.line}`));
  heading.append(el("strong", "", u.name), location);
  button.append(
    heading,
    el("span", "chip access", cap(item.visibility)),
    el("span", "dim", count(u.decisions, "decision")),
  );
}

function browsePrograms(path) {
  switchTo("programs");
  state.path = path;
  refresh();
  $("search").focus({ preventScroll: true });
  $("review").scrollIntoView();
}

function focusDetail() {
  $("detail").focus({ preventScroll: true });
  $("detail").scrollIntoView({ block: "start" });
}

function followProgram(target, group, index) {
  programTrail.push({
    path: state.path,
    page: state.page,
    selected: state.selected,
    query: $("search").value,
    visibility: $("visibility").value,
    group,
    index,
  });
  // The target position is an index within this file, independent of any filters.
  $("search").value = $("visibility").value = "";
  state.path = target.path;
  state.page = Math.floor(target.position / pageSize);
  drawList(target.position % pageSize);
  focusDetail();
}

function backToProgram() {
  const old = programTrail.pop();
  state.path = old.path;
  state.page = old.page;
  $("search").value = old.query;
  $("visibility").value = old.visibility;
  drawList(old.selected, old);
  const link = $("detail").querySelector(`.${old.group} [data-edge="${old.index}"]`);
  link.focus({ preventScroll: true });
  link.scrollIntoView({ block: "nearest" });
}

function programEdges(item, group, title, restore) {
  const section = el("section", group);
  const links = item[group];
  const ambiguous = group === "callers" && item.repeated;
  section.append(el("h3", "label", ambiguous ? title : `${title} · ${links.length}`));
  if (ambiguous) {
    section.append(el("p", "", "This name has multiple declarations. Uses cannot be assigned uniquely."));
  } else if (!links.length) {
    section.append(
      el(
        "p",
        "",
        group === "uses" ? "No recorded local uses." : "No recorded local references to this declaration.",
      ),
    );
  } else {
    const list = view.pages.pagedRows(title.toLowerCase(), 6, ({ name, target }, index) => {
      const row = el("div", "edge");
      if (!target) {
        row.append(el("p", "mono", `${name} · multiple declarations`));
        return row;
      }
      const label = `${name} · line ${target.line}`;
      const link = button(label, () => followProgram(target, group, index), "link mono");
      link.dataset.edge = index;
      row.append(link, el("span", "print-only mono", label));
      return row;
    });
    list.show(links, restore?.group === group ? restore.index : 0);
    section.append(list.box);
  }
  return section;
}

// Prefer namespace boundaries on narrow screens. Bound the markup for long input.
function programHeading(name) {
  if (name.length > 512) return el("h2", "program-name", name);
  const heading = el("h2", "program-name");
  for (const part of name.split(".")) {
    if (heading.hasChildNodes()) heading.append(".", el("wbr"));
    heading.append(part);
  }
  return heading;
}

function showProgram(item, restore) {
  const side = $("detail");
  const u = item.unit;
  const header = el("div", "title-line");
  if (programTrail.length) {
    const back = button("Back to previous program", backToProgram, "link");
    back.id = "programBack";
    side.append(back);
  }
  header.append(el("code", "", u.kind), el("span", "chip access", cap(item.visibility)));
  if (u.semantic) header.append(el("span", "hint", "Compiler classified"));
  side.append(
    header,
    programHeading(u.name),
    el("code", "path", `${item.path}:${item.line}`),
    el(
      "p",
      "unit-facts",
      [
        count(u.program_lines, "line"),
        count(u.parameters, "parameter"),
        count(u.decisions, "decision"),
        u.documented ? "Documented" : "No docstring recorded",
      ].join(" · "),
    ),
    programEdges(item, "uses", "Uses", restore),
    programEdges(item, "callers", "Referenced by", restore),
    el(
      "p",
      "meta",
      "Direct references in this file. Implicit uses, notation and other files can add connections.",
    ),
  );
  if (state.files) {
    const edit = button(`Edit at line ${u.line}`, () => view.revise(item), "edit program-edit");
    edit.prepend(icon("edit"));
    side.append(edit);
  }
  const list = button("Return to program list", () => $("items").children[state.selected].focus(), "link");
  list.id = "programList";
  side.append(list);
}

view.programs = {
  visiblePrograms,
  programRow,
  browsePrograms,
  showProgram,
  focusDetail,
  clearTrail() {
    programTrail.length = 0;
  },
};
