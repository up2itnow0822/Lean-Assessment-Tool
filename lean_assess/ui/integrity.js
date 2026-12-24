// Cross-check internal v1 relationships. This cannot authenticate a report or
// reconstruct its programs. Use iterative graph walks, including on long chains.
function connected(graph, start, seen) {
  const pending = [start];
  const result = [];
  seen.add(start);
  while (pending.length) {
    const node = pending.pop();
    result.push(node);
    for (const next of graph.get(node)) {
      if (seen.has(next)) continue;
      seen.add(next);
      pending.push(next);
    }
  }
  return result;
}

function checkLocations(file) {
  let previous = 0,
    lines = 0;
  for (const u of file.declarations) {
    const start = u.prefix_line ?? u.line;
    matching(previous <= start && start <= u.line && u.line <= u.end_line);
    previous = u.line;
    lines += u.program_lines;
  }
  // Consecutive declarations can occupy the same physical source line.
  const shared = lines - file.program_lines;
  matching(shared >= 0 && shared <= Math.max(0, file.units - 1));
}

function checkDeclarations(file) {
  checkLocations(file);
  const names = file.declarations.filter((u) => !u.name.startsWith("<"));
  const graph = new Map(names.map((u) => [u.name, []]));
  let links = 0;
  for (const u of file.declarations) {
    matching(new Set(u.references).size === u.references.length);
    for (const ref of u.references) {
      matching(graph.has(ref));
      if (!graph.has(u.name)) continue;
      graph.get(u.name).push(ref);
      graph.get(ref).push(u.name);
      links++;
    }
  }
  const stats = file.cohesion;
  matching(stats.named === graph.size && stats.links === links);
  matching(stats.public === names.filter((u) => u.public).length);
  const seen = new Set();
  let largest = 0,
    groups = 0;
  for (const name of graph.keys()) {
    if (seen.has(name)) continue;
    groups++;
    largest = Math.max(largest, connected(graph, name, seen).length);
  }
  matching(groups === stats.groups && largest === stats.largest_group);
}

function postorder(graph) {
  const seen = new Set(),
    result = [];
  for (const root of graph.keys()) {
    if (seen.has(root)) continue;
    const stack = [[root, false]];
    while (stack.length) {
      const [node, leaving] = stack.pop();
      if (leaving) result.push(node);
      else if (!seen.has(node)) {
        seen.add(node);
        stack.push([node, true]);
        for (const next of graph.get(node)) if (!seen.has(next)) stack.push([next, false]);
      }
    }
  }
  return result;
}

function checkRoots({ files, modules, policy }) {
  const roots = new Set(policy.source_roots || []);
  for (const path of modules.unmatched_source_roots || []) matching(roots.has(path));
  if (modules.ambiguous_imports || modules.source_root_hints?.length)
    matching(files.length > 1 && files.some((f) => f.imports.length));
}

function checkImports({ files, modules }) {
  const graph = new Map(),
    backwards = new Map();
  for (const f of files) {
    if (!f.units) matching(!f.local_imports.length);
    else {
      graph.set(f.path, f.local_imports);
      backwards.set(f.path, []);
    }
  }
  for (const [path, targets] of graph) {
    matching(new Set(targets).size === targets.length);
    for (const next of targets) {
      matching(graph.has(next));
      backwards.get(next).push(path);
    }
  }
  const cycles = new Set(),
    seen = new Set();
  for (const node of postorder(graph).reverse()) {
    if (seen.has(node)) continue;
    const group = connected(backwards, node, seen);
    if (group.length > 1 || graph.get(node).includes(node)) cycles.add(JSON.stringify(group.sort()));
  }
  matching(cycles.size === modules.cycle_groups.length);
  for (const group of modules.cycle_groups) matching(cycles.delete(JSON.stringify([...group].sort())));
}

// The viewer limits keep all integer costs, weights and counts below 2^53.
function nearestEven(numerator, denominator) {
  const floor = Math.floor(numerator / denominator);
  const twice = 2 * (numerator % denominator);
  if (twice === denominator) return floor + (floor % 2);
  return floor + Number(twice > denominator);
}

function deduction(score, key, loss, units, legacy) {
  if (legacy) {
    // Reproduce the original floating-point quotient, including its rounding.
    matching(score.penalties[key] === Math.round(loss * 100) / 100);
    return nearestEven(loss / score.divisor, 1);
  }
  matching(score.penalties[key] === loss / 10);
  return nearestEven(loss, 2 * Math.max(5, units));
}

function checkScores(score, units, observations, report) {
  const legacy = legacyScoring(report);
  const severity = { error: 0, warning: 0, info: 0 };
  const penalties = new Map(),
    errors = new Set();
  for (const d of observations) {
    severity[d.severity]++;
    const factor = boot.confidence[d.confidence];
    const cost = boot.costs[d.severity] * (legacy ? factor : Math.round(10 * factor));
    penalties.set(d.dimension, (penalties.get(d.dimension) || 0) + cost);
    if (d.severity === "error") errors.add(d.dimension);
  }
  for (const k of Object.keys(severity)) matching(score.severity[k] === severity[k]);
  matching(score.error_cap === Boolean(errors.size));
  matching(score.divisor === Math.max(1, units / 5));
  let total = 0,
    scale = 0;
  for (const [key, weight] of Object.entries(report.policy.weights)) {
    const loss = penalties.get(key) || 0;
    const points = deduction(score, key, loss, units, legacy);
    const cap = errors.has(key) ? 55 : 100;
    const actual = Math.min(cap, Math.max(0, 100 - points));
    matching(score.dimensions[key] === (units ? actual : null));
    total += weight * actual;
    scale += weight;
  }
  const expected = Math.min(errors.size ? 69 : 100, nearestEven(total, scale));
  matching(score.overall === (units ? expected : null));
}

function checkSeverity({ gate, findings, comparison }, reasons) {
  const levels = ["error", "warning", "info"];
  const cutoff = levels.indexOf(gate.fail_on);
  const count = findings.filter((d) => d.state !== "retained" && levels.indexOf(d.severity) <= cutoff).length;
  if (count) {
    const prefix = `${count} ${comparison ? "new " : ""}`,
      suffix = ` at ${gate.fail_on} or higher`;
    const noun = count === 1 ? "finding" : "findings";
    // Versions before 1.5 emitted the literal "finding(s)".
    matching(reasons.delete(`${prefix}${noun}${suffix}`) || reasons.delete(`${prefix}finding(s)${suffix}`));
  }
}

function checkGate(report) {
  const { gate, score } = report;
  const reasons = new Set(gate.reasons);
  matching(gate.passed === !reasons.size && reasons.size === gate.reasons.length);
  checkSeverity(report, reasons);
  const actual = { ...score.dimensions, overall: score.overall };
  for (const [key, minimum] of Object.entries({ ...gate.thresholds, overall: gate.minimum })) {
    const value = actual[key];
    // An unscored review fails every positive minimum. Zero disables this gate.
    if ((value ?? 0) < minimum)
      matching(reasons.delete(`${key} is ${value ?? "unscored"}, minimum ${minimum}`));
  }
  matching(reasons.size === 0);
}

view.integrity = { checkDeclarations, checkImports, checkScores, checkGate, checkRoots };
