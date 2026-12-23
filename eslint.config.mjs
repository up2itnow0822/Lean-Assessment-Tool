// The local workbench and offline report share these browser scripts.
export default [
  {
    files: ["lean_assess/ui/*.js"],
    languageOptions: { sourceType: "script", ecmaVersion: 2022 },
    rules: {
      "no-eval": "error",
      "no-implied-eval": "error",
      "no-new-func": "error",
      "no-script-url": "error",
      "no-restricted-globals": ["error", "localStorage", "sessionStorage", "indexedDB"],
      "no-restricted-properties": [
        "error",
        { property: "innerHTML", message: "Display user text with textContent." },
        { property: "outerHTML", message: "Construct nodes with DOM methods." },
        { property: "insertAdjacentHTML", message: "Construct nodes with DOM methods." },
        { object: "document", property: "write" },
        { object: "document", property: "cookie" },
      ],
      "no-constant-binary-expression": "error",
      "no-duplicate-case": "error",
      "no-fallthrough": "error",
      "no-unreachable": "error",
      "no-unsafe-optional-chaining": "error",
      "no-unexpected-multiline": "error",
      "no-async-promise-executor": "error",
    },
  },
];
