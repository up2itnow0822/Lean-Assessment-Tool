// Data-only rules for the scripts shared by the workbench and offline report.
import rules from "./tools/browser-rules.json" with { type: "json" };

export default [
  {
    files: ["lean_assess/ui/*.js"],
    languageOptions: { sourceType: "script", ecmaVersion: 2022 },
    rules,
  },
];
