#!/usr/bin/env bash
# Full offline check after installing the prerequisites documented in CONTRIBUTING.md.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${SARIF_SCHEMA:?Set SARIF_SCHEMA to a local, pinned SARIF 2.1.0 schema}"
export SARIF_SCHEMA
lean --version | grep -F '4.38.0-rc2'
lake --version
command -v markdown-it
python3 -c 'import jsonschema, playwright'
ruff check lean_assess tests tools
ruff format --check lean_assess tests tools
cat lean_assess/ui/{common,policy,pages,programs,table,revision,integrity,report,selection,app}.js | node --check
if [[ -n "${CSLIB_SOURCE:-}" ]]; then
  python3 -m tools.export_cslib "$CSLIB_SOURCE" | cmp - lean_assess/cslib-scope.txt
  python3 -m tools.example_study "$CSLIB_SOURCE"
fi
lean lean_assess/Bridge.lean
lean --run tools/ExportPredicates.lean | diff -u lean_assess/std-predicates.txt -
lean --run tools/InputOracle.lean | diff -u lean_assess/std-inputs.txt -
lean --run tools/RecursorOracle.lean | diff -u lean_assess/init-recursors.txt -
lean --run tools/ExportTypeInputs.lean | diff -u lean_assess/init-types.txt -
lean --run tools/ExportTypeInputs.lean layouts | diff -u lean_assess/init-layouts.txt -
lean --run tools/PublicNames.lean | diff -u lean_assess/public-names.txt -
lean --run tools/ExportKeywords.lean | diff -u lean_assess/keywords.txt -
python3 -m tools.literal_study > /dev/null
echo 'Literal comparison passed.'
python3 -m unittest tools.browser_programs tools.browser_projects tools.browser_test tools.browser_layout tools.browser_saved tools.browser_print tools.browser_audit -v
python3 -m unittest discover -v
python3 -m tools.smoke --compiler
