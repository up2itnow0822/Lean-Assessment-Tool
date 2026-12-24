// Display only the recorded values, even when the current defaults have changed.
const ruleFields = [
  ["line_length", "Line length"],
  ["declaration_lines", "Declaration lines"],
  ["decisions", "Decisions"],
  ["parameters", "Parameters"],
  ["duplicate_tokens", "Duplicate tokens"],
  ["cohesion_minimum", "Cohesion minimum"],
  ["dependencies", "Dependencies"],
  ["public_limit", "Public limit"],
];

function gateDetails({ gate, comparison }) {
  const limits = Object.entries(gate.thresholds).map(([key, value]) => `${cap(key)} ${value}`);
  if (gate.minimum) limits.unshift(`Overall ${gate.minimum}`);
  const target = comparison ? "new findings" : "findings";
  const severity =
    gate.fail_on === "never"
      ? "No severity threshold."
      : `Fail on ${target} at ${gate.fail_on} severity or higher.`;
  return [severity, limits.length ? `Minimum scores · ${limits.join(" · ")}` : "No minimum scores."];
}

function listSetting(values, empty, limit = 4096) {
  if (!values?.length) return empty;
  const parts = [];
  let remaining = limit;
  for (const value of values) {
    const label = JSON.stringify(value);
    if (label.length > remaining) {
      parts.push("… (full list in JSON)");
      break;
    }
    parts.push(label);
    remaining -= label.length + 2;
  }
  return parts.join(", ");
}

function scopeSettings(policy) {
  return [
    ["Source directories", listSetting(policy.source_roots, "Conventional module paths")],
    ["Exclusion patterns", listSetting(policy.exclude, "None")],
    ["Ignored rules", listSetting(policy.ignore, "None")],
  ];
}

function activePolicy(policy) {
  const section = el("section", "policy");
  section.append(el("h3", "", "Active assessment policy"));
  for (const [name, value] of scopeSettings(policy)) {
    const row = el("p");
    row.append(el("strong", "", name), el("code", "", value));
    section.append(row);
  }
  section.append(el("h4", "", "Rule settings"));
  const limits = el("dl");
  for (const [key, label] of ruleFields) {
    const row = el("div");
    row.append(el("dt", "", label), el("dd", "", policy[key]));
    limits.append(row);
  }
  section.append(limits);
  return section;
}

function policyNotice(policy, notices) {
  if (policy.ignore.length) {
    const rules = policy.ignore.length > 50 ? listSetting(policy.ignore) : policy.ignore.join(", ");
    notices.append(el("p", "", `Ignored rules · ${rules}`));
  }
  if (!policy.exclude.length) return;
  const filters = listSetting(policy.exclude, "None", 180);
  const note = el("p", "", `Exclusion patterns · ${filters} `);
  note.append(button("Inspect policy", () => view.scoring(true), "link"));
  notices.append(note);
}

function printPolicy(report) {
  const { policy, gate } = report;
  const weights = dims.map((k) => `${cap(k)} ${policy.weights[k]}`);
  const values = ruleFields.map(([k, label]) => `${label} ${policy[k]}`);
  const panel = $("printPolicy");
  panel.replaceChildren(
    el("h3", "", "Assessment policy"),
    el("p", "", [gate.passed ? "Gate passed" : "Gate failed", ...gateDetails(report)].join(" · ")),
    el("p", "", `Weights · ${weights.join(" · ")}`),
    el("p", "", `Rule settings · ${values.join(" · ")}`),
  );
  for (const [label, text] of scopeSettings(policy)) panel.append(el("p", "", `${label} · ${text}`));
}

view.policy = { activePolicy, gateDetails, policyNotice, printPolicy };
