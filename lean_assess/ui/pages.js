// Keep paging controls stable for keyboard users while replacing only the current rows.
function pagedRows(label, size, render) {
  const box = el("div", "paged"),
    bar = el("div", "paging"),
    status = el("span", "hint"),
    rows = el("div", "page-rows");
  let entries = [],
    start = 0;
  const previous = button("", () => turn(-size), "previous");
  const next = button("", () => turn(size));
  previous.append(icon("arrow"));
  next.append(icon("arrow"));
  previous.setAttribute("aria-label", `Previous ${label} page`);
  next.setAttribute("aria-label", `Next ${label} page`);
  status.setAttribute("role", "status");
  bar.append(status);
  box.append(bar, rows);

  function draw() {
    const shown = entries.slice(start, start + size);
    if (entries.length > size) {
      if (!bar.contains(next)) bar.append(previous, next);
    } else {
      previous.remove();
      next.remove();
    }
    previous.disabled = !start;
    next.disabled = start + size >= entries.length;
    status.textContent = entries.length ? `${start + 1}–${start + shown.length} of ${entries.length}` : "";
    bar.hidden = entries.length <= size;
    rows.replaceChildren(...shown.map((entry, i) => render(entry, start + i)));
    return shown.length;
  }

  function turn(step) {
    start += step;
    const length = draw();
    const direction = step > 0 ? next : previous;
    const other = step > 0 ? previous : next;
    (direction.disabled ? other : direction).focus({ preventScroll: true });
    bar.scrollIntoView({ block: "nearest" });
    pager.afterDraw?.(start, length);
  }

  const pager = {
    box,
    rows,
    show(items, index = 0) {
      entries = items;
      start = Math.floor(index / size) * size;
      const length = draw();
      pager.afterDraw?.(start, length);
    },
  };
  return pager;
}

// Search resets paging, including when the query is cleared. Never put the query on paper.
function filePages(files, label, size, path, render, onRange) {
  const search = el("input", "path-query");
  search.type = "search";
  search.placeholder = "Find a file";
  search.setAttribute("aria-label", `Search ${label}`);
  const list = pagedRows(label, size, render);
  function filter() {
    const query = search.value.toLowerCase();
    const matches = query ? files.filter((f) => path(f).toLowerCase().includes(query)) : files;
    list.afterDraw = (start, length) => onRange?.(start, length, matches.length, search.value);
    list.show(matches);
    if (!matches.length) list.rows.append(el("p", "empty", "No matching file."));
  }
  search.addEventListener("input", filter);
  filter();
  if (onRange || files.length > size) list.box.prepend(search);
  return list.box;
}

function changePaths(box, key, label, paths) {
  const group = el("section", "changed-paths");
  group.id = key;
  group.append(
    el("h3", "", label),
    filePages(
      paths,
      label.toLowerCase(),
      25,
      (path) => path,
      (path) => el("p", "mono hint", path),
    ),
  );
  box.append(group);
}

function showPageNumber(pages) {
  $("jump").hidden = pages < 3;
  $("pageNumber").max = pages;
  $("pageNumber").value = state.page + 1;
  $("pageCount").textContent = `of ${pages}`;
}

function jumpPage() {
  const field = $("pageNumber");
  if ($("jump").hidden || !field.reportValidity()) return;
  viewPage(field.valueAsNumber - 1);
}

function viewPage(page) {
  view.programs.clearTrail();
  state.page = page;
  drawList();
  const first = $("items").firstElementChild;
  first.focus({ preventScroll: true });
  first.scrollIntoView({ block: "nearest" });
}

$("pageNumber").addEventListener("keydown", (event) => {
  if (event.key === "Enter") jumpPage();
});
$("goPage").onclick = jumpPage;

view.pages = { pagedRows, filePages, changePaths, showPageNumber, viewPage };
