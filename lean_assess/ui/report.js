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

function checkRatings(score, units) {
  for (const value of [score.overall, ...Object.values(score.dimensions)])
    matching((units === 0) === (value === null));
  matching(score.error_cap === Boolean(score.severity.error));
  if (score.error_cap && units) matching(score.overall <= 69);
}

function checkFile(f, mode) {
  matching(f.units === f.declarations.length && f.proofs_excluded === f.proof_ranges.length);
  matching(f.embedded_excluded === f.embedded_ranges.length);
  matching(f.compiler.classified_units === f.declarations.filter((unit) => unit.semantic).length);
  matching((mode === "trusted") === Boolean(f.compiler.version));
  if (mode === "source") matching(!f.compiler.classified_units && f.compiler.version === null);
  for (const [start, end] of f.proof_ranges) matching(start <= end);
  for (const [a, b, c, d] of f.embedded_ranges) matching(c > a || (a === c && d > b));
  checkRatings(f.score, f.units);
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
    files.set(f.path, { error: 0, warning: 0, info: 0, total: 0 });
    for (const key of Object.keys(totals)) totals[key] += f[key];
    scored += Number(f.units > 0);
    links += f.local_imports.length;
    unknown += f.unknown_commands.length;
  }
  const s = report.summary;
  matching(files.size === s.files && scored === s.scored_files);
  matching(links === report.modules.local_edges && unknown === s.unknown_commands);
  checkRatings(report.score, s.units);
  for (const key of Object.keys(totals)) matching(s[key] === totals[key]);
  return files;
}

function checkResolved(c, paths, identities) {
  const prior = new Set(c.resolved_fingerprints);
  matching(prior.size === c.resolved && c.resolved_fingerprints.length === c.resolved);
  for (const id of prior) matching(!identities.has(id));
  if (c.resolved_findings) {
    matching(c.resolved_findings.length === c.resolved);
    for (const f of c.resolved_findings) matching(prior.delete(f.fingerprint) && paths.has(f.path));
  }
}

function checkComparison(c, states, paths, identities) {
  if (!c) return matching(states.retained + states.new === 0);
  matching(!states.observed && c.retained === states.retained && c.new === states.new);
  checkResolved(c, paths, identities);
  checkScope(c, paths);
}

function checkScope(c, paths) {
  if (c.added_files?.length || c.missing_files?.length) matching(c.score_delta === null);
  if (c.out_of_scope) matching(c.missing_files?.length);
  for (const file of c.added_files || []) matching(paths.has(file));
  for (const file of c.missing_files || []) matching(!paths.has(file));
}

function checkGate({ gate, score, findings }) {
  const levels = ["error", "warning", "info"];
  const cutoff = levels.indexOf(gate.fail_on);
  const fails = findings.some((d) => d.state !== "retained" && levels.indexOf(d.severity) <= cutoff);
  let reasons = Number(fails) + Number(score.overall < gate.minimum);
  for (const [dimension, minimum] of Object.entries(gate.thresholds))
    reasons += Number(score.dimensions[dimension] < minimum);
  matching(gate.passed === !reasons && gate.reasons.length === reasons);
}

function checkFindings(report, files) {
  const identities = new Set();
  const states = { new: 0, retained: 0, observed: 0 };
  const severity = { error: 0, warning: 0, info: 0 };
  for (const d of report.findings) {
    const file = files.get(d.path);
    matching(file && !identities.has(d.fingerprint) && d.column < d.end_column);
    matching(d.evidence !== "compiler" || report.mode === "trusted");
    identities.add(d.fingerprint);
    states[d.state]++;
    severity[d.severity]++;
    file[d.severity]++;
    file.total++;
  }
  for (const k of Object.keys(severity)) matching(report.score.severity[k] === severity[k]);
  for (const f of report.files) {
    const counts = files.get(f.path);
    matching(f.finding_count === counts.total);
    for (const k of Object.keys(severity)) matching(f.score.severity[k] === counts[k]);
    for (const path of f.local_imports) matching(files.has(path));
  }
  matching(report.summary.findings === identities.size);
  checkGate(report);
  checkComparison(report.comparison, states, files, identities);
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
