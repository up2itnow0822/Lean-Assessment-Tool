// This reader uses only the bundled v1 schema. A report cannot provide rules,
// regular expressions, templates or instructions for the browser or server.
const maxReportBytes = 64 * 1024 * 1024;

function invalidReport(message = "Choose an unmodified Lean Code Assesser v1 JSON report.") {
  throw new Error(message);
}

function reportLimits(text) {
  // Bound container depth and structure before allocating the parsed object.
  // Count member separators so that JSON.parse cannot silently hide duplicate keys.
  let quoted = false;
  let depth = 0;
  let members = 0;
  let work = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (quoted) {
      if (c === "\\") i++;
      else if (c === '"') quoted = false;
    } else if (c === '"') quoted = true;
    else if ("[{".includes(c)) {
      depth++;
      work++;
    } else if ("]}".includes(c)) depth--;
    else if (c === ":") members++;
    else if (c === ",") work++;
    if (depth > 16 || work > 4000000) invalidReport("This report is too complex. Use a smaller review.");
  }
  return members;
}

function recordCheck(schema, compile) {
  const fields = new Map(Object.entries(schema.properties).map(([k, v]) => [k, compile(v)]));
  const required = schema.required || [];
  return (value, seen) => {
    if (!value || typeof value !== "object" || Array.isArray(value)) invalidReport();
    for (const key of required) if (!Object.hasOwn(value, key)) invalidReport();
    for (const key of Object.keys(value)) {
      const check = fields.get(key);
      if (!check) invalidReport("Unsupported report fields. Use a matching version of the workbench.");
      seen.keys++;
      check(value[key], seen);
    }
  };
}

function listCheck(schema, compile) {
  const child = compile(schema.items);
  return (value, seen) => {
    if (!Array.isArray(value)) invalidReport();
    if (value.length < (schema.minItems || 0) || value.length > (schema.maxItems ?? 350000)) invalidReport();
    for (const item of value) child(item, seen);
    if (schema.uniqueItems && new Set(value).size !== value.length) invalidReport();
  };
}

function scalarCheck(schema) {
  if (schema.enum)
    return (value) => {
      if (!schema.enum.includes(value)) invalidReport();
    };
  if (schema.const !== undefined)
    return (value) => {
      if (value !== schema.const) invalidReport();
    };
  if (schema.type === "string" || schema.type?.[0] === "string") return stringCheck(schema);
  if (schema.type === "boolean") return () => {};
  return numericCheck(schema);
}

function numericCheck(schema) {
  const min = schema.minimum ?? -100;
  const max = schema.maximum ?? Number.MAX_SAFE_INTEGER;
  return (value) => {
    if (!Number.isFinite(value) || value < min || value > max) invalidReport();
  };
}

function stringCheck(schema) {
  const pattern = schema.pattern ? new RegExp(schema.pattern, "u") : null;
  return (value) => {
    if (value.length < (schema.minLength || 0) || value.length > 2097152) invalidReport();
    if (/[\p{Control}\p{Bidi_Control}\p{Surrogate}]/u.test(value))
      invalidReport("Report text contains hidden controls or invalid Unicode.");
    if (pattern && !pattern.test(value)) invalidReport();
  };
}

function shapeCheck(schema) {
  const cache = new Map();
  function compile(spec) {
    if (spec.$ref) return compile(schema.$defs[spec.$ref.split("/").pop()]);
    if (cache.has(spec)) return cache.get(spec);
    // The sole union in v1 is a nullable comparison. Primitive nullable
    // fields use [type, "null"]. Unknown object members are never rendered.
    const check = spec.oneOf ? nullable(compile(spec.oneOf[1])) : typedCheck(spec, compile);
    cache.set(spec, check);
    return check;
  }
  return compile(schema);
}

function nullable(check) {
  return (value, seen) => {
    if (value !== null) check(value, seen);
  };
}

function typedCheck(spec, compile) {
  if (spec.type === "array") return listCheck(spec, compile);
  if (spec.type === "object") return recordCheck(spec, compile);
  const type = Array.isArray(spec.type) ? spec.type[0] : spec.type;
  const check = scalarCheck(spec);
  function accept(value) {
    if (type === "integer") {
      if (!Number.isSafeInteger(value)) invalidReport();
    } else if (type && typeof value !== type) invalidReport();
    check(value);
  }
  return Array.isArray(spec.type) ? nullable(accept) : accept;
}

function matching(condition) {
  if (!condition) invalidReport("Report totals or references disagree. Export the report again.");
}

function checkFile(f, mode) {
  matching(f.units === f.declarations.length && f.proofs_excluded === f.proof_ranges.length);
  matching(f.embedded_excluded === f.embedded_ranges.length);
  matching(f.compiler.classified_units === f.declarations.filter((unit) => unit.semantic).length);
  matching((mode === "trusted") === Boolean(f.compiler.version));
  if (mode === "source") matching(!f.compiler.classified_units && f.compiler.version === null);
  for (const [start, end] of f.proof_ranges) matching(start <= end);
  for (const [a, b, c, d] of f.embedded_ranges) matching(c > a || (a === c && d > b));
  view.integrity.checkDeclarations(f);
}

function checkAssertionTotals({ files, summary }) {
  let checks = 0,
    unconfirmed = 0;
  for (const f of files) {
    checks += f.checks ?? 0;
    unconfirmed += f.unconfirmed_check_locations?.length ?? 0;
  }
  matching(checks === (summary.checks ?? 0));
  matching(unconfirmed === (summary.unconfirmed_checks ?? 0));
}

function checkFiles(report) {
  const files = new Map();
  const totals = {
    units: 0,
    program_lines: 0,
    proofs_excluded: 0,
    embedded_excluded: 0,
    uncertain_regions: 0,
  };
  let scored = 0;
  let links = 0;
  let unknown = 0;
  for (const f of report.files) {
    matching(f.path.length > 0 && !files.has(f.path));
    checkFile(f, report.mode);
    matching(f.compiler.version === report.files[0].compiler.version);
    files.set(f.path, []);
    for (const key of Object.keys(totals)) totals[key] += f[key];
    scored += Number(f.units > 0);
    links += f.local_imports.length;
    unknown += f.unknown_commands.length;
  }
  const s = report.summary;
  checkAssertionTotals(report);
  matching(files.size === s.files && scored === s.scored_files);
  matching(links === report.modules.local_edges && unknown === s.unknown_commands);
  view.integrity.checkRoots(report);
  view.integrity.checkImports(report);
  for (const key of Object.keys(totals)) matching(s[key] === totals[key]);
  return files;
}

function namedProgram(item) {
  return item.name && !item.name.startsWith("<") && item.kind !== "example" && item.kind !== "#guard";
}

// Every move key makes a row eligible for a future comparison, even if this
// report has no baseline. A line can be shared by several declarations. Sweep
// the rows in source order once and track the last end for each written name.
function checkMoveLocations(file, observations) {
  const rows = observations.filter((d) => d.move_key).sort((a, b) => a.line - b.line || a.column - b.column);
  if (!rows.length) return;
  const declarations = file.declarations;
  const ends = new Map();
  let i = 0;
  for (const row of rows) {
    while (i < declarations.length) {
      const item = declarations[i];
      if ((item.prefix_line ?? item.line) > row.line) break;
      if (namedProgram(item)) ends.set(item.name, Math.max(ends.get(item.name) || 0, item.end_line));
      i++;
    }
    matching(row.line <= ends.get(row.declaration));
  }
  checkExcludedLocations(file, rows);
}

// Embedded ranges use exclusive endpoints. Whole proof records store only
// lines. Either endpoint line can also contain program text.
function checkExcludedLocations(file, rows) {
  const ranges = [...file.embedded_ranges];
  for (const [a, b] of file.proof_ranges) if (b > a + 1) ranges.push([a + 1, 1, b, 1]);
  ranges.sort(([a, b], [c, d]) => a - c || b - d);
  let i = 0;
  for (const { line, column } of rows) {
    while (i < ranges.length) {
      const [a, b, c, d] = ranges[i];
      if (line < a || (line === a && column < b)) break;
      matching(line > c || (line === c && column >= d));
      i++;
    }
  }
}

function checkResolved(c, priorPaths, identities) {
  const prior = new Set(c.resolved_fingerprints);
  matching(prior.size === c.resolved && c.resolved_fingerprints.length === c.resolved);
  for (const id of prior) matching(!identities.has(id));
  if (c.resolved_findings) {
    matching(c.resolved_findings.length === c.resolved);
    for (const f of c.resolved_findings) matching(prior.delete(f.fingerprint) && priorPaths.has(f.path));
  }
}

function checkComparison({ comparison: c, score }, states, paths, identities) {
  if (!c) return matching(states.retained + states.new === 0);
  matching(!states.observed && c.retained === states.retained && c.new === states.new);
  const previous = checkScope(c, paths);
  checkResolved(c, previous, identities);
  if (c.possible_moves) checkMoves(c, identities);
  if (c.score_delta !== null) {
    const prior = score.overall - c.score_delta;
    matching(score.overall !== null && prior >= 0 && prior <= 100);
  }
}

function uniqueDestinations(identities) {
  const unique = new Map();
  for (const row of identities.values()) {
    if (!row.move_key || row.state !== "new") continue;
    unique.set(row.move_key, unique.has(row.move_key) ? null : row.fingerprint);
  }
  return unique;
}

function checkMoves(c, identities) {
  const resolved = new Map((c.resolved_findings || []).map((d) => [d.fingerprint, d]));
  const missing = new Set(c.missing_files);
  const oldIds = new Set(c.resolved_fingerprints);
  const earlier = new Set();
  const unique = uniqueDestinations(identities);
  let outside = 0;
  for (const { previous: old, current } of c.possible_moves) {
    const found = identities.get(current);
    matching(found && found.rule === old.rule && found.path !== old.path);
    matching(unique.get(old.move_key) === current);
    unique.delete(old.move_key);
    matching(!earlier.has(old.fingerprint) && !identities.has(old.fingerprint));
    earlier.add(old.fingerprint);
    const was = resolved.get(old.fingerprint);
    if (was) {
      matching(was.path === old.path && was.line === old.line && was.rule === old.rule);
    } else {
      matching(!oldIds.has(old.fingerprint) && missing.has(old.path));
      outside++;
    }
  }
  matching(outside <= (c.out_of_scope || 0));
}

function checkScope(c, paths) {
  const missing = c.missing_files || [];
  const added = c.added_files || [];
  const previous = new Set(paths.keys());
  if (added.length || missing.length) matching(c.score_delta === null);
  if (c.out_of_scope) matching(missing.length);
  for (const file of added) {
    matching(previous.delete(file));
    matching(paths.get(file).every((finding) => finding.state === "new"));
  }
  for (const file of missing) matching(!paths.has(file));
  const size = previous.size + missing.length;
  matching(size > 0 && size <= 20000);
  matching(c.retained + c.resolved + (c.out_of_scope || 0) <= 150000);
  return previous;
}

function checkAssertions(f, observations, mode) {
  const failures = observations.filter((d) => d.rule === "COR011");
  const positions = f.unconfirmed_check_locations ?? [];
  matching(failures.length + positions.length <= (f.checks ?? 0));
  if (!failures.length && !positions.length) return;
  matching(mode === "trusted" && failures.every((d) => d.evidence === "compiler"));
  const unique = new Set(failures.map((d) => `${d.line}:${d.column}`));
  matching(unique.size === failures.length);
  let priorLine = 0,
    priorColumn = 0;
  for (const [line, column] of positions) {
    matching(line > priorLine || (line === priorLine && column > priorColumn));
    matching(!unique.has(`${line}:${column}`));
    priorLine = line;
    priorColumn = column;
  }
}

function checkFindings(report, files) {
  const identities = new Map();
  const states = { new: 0, retained: 0, observed: 0 };
  for (const d of report.findings) {
    const group = files.get(d.path);
    matching(group && !identities.has(d.fingerprint) && d.column < d.end_column);
    matching(d.evidence !== "compiler" || report.mode === "trusted");
    identities.set(d.fingerprint, d);
    states[d.state]++;
    group.push(d);
  }
  for (const f of report.files) {
    const observations = files.get(f.path);
    matching(f.finding_count === observations.length);
    checkAssertions(f, observations, report.mode);
    checkMoveLocations(f, observations);
    view.integrity.checkScores(f.score, f.units, observations, report);
  }
  matching(report.summary.findings === identities.size);
  view.integrity.checkScores(report.score, report.summary.units, report.findings, report);
  view.integrity.checkGate(report);
  checkComparison(report, states, files, identities);
}

function parseReport(text) {
  const members = reportLimits(text);
  let r;
  try {
    r = JSON.parse(text);
  } catch {
    invalidReport("The file is not valid JSON. Choose a saved JSON report.");
  }
  if (r?.schema !== boot.contract.properties.schema.const)
    invalidReport("Unknown report format. Choose a Lean Code Assesser v1 JSON report.");
  const seen = { keys: 0 };
  shapeCheck(boot.contract)(r, seen);
  if (seen.keys !== members) invalidReport("Duplicate fields in JSON. Choose a new export.");
  if (!/^1\.\d{1,6}\.\d{1,6}$/u.test(r.version)) invalidReport();
  if (r.files.length > 20000 || r.findings.length > 150000 || r.gate.reasons.length > 8)
    invalidReport("This report exceeds the viewer limits. Use a smaller review.");
  checkFindings(r, checkFiles(r));
  return r;
}

async function readReport(file, active) {
  if (!file.name.toLowerCase().endsWith(".json")) invalidReport("Choose a .json file.");
  if (file.size > maxReportBytes) invalidReport("Choose a report of 64 MiB or less.");
  let bytes, text;
  try {
    bytes = await file.arrayBuffer();
    if (!active()) return null;
    text = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  } catch {
    invalidReport("Choose a readable UTF-8 JSON report.");
  }
  const report = parseReport(text);
  return { report, data: new Blob([bytes], { type: "application/json" }) };
}

view.readReport = readReport;
