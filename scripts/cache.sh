#!/usr/bin/env bash
# Fetch only the Mathlib modules used in the collection and their imports.
set -euo pipefail
modules=$(awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' results/*/*.lean | LC_ALL=C sort -u)
if [[ -z "$modules" ]]; then echo "No Mathlib imports found." >&2; exit 1; fi
# Module names contain no spaces. Pass one argument per module.
set -f
lake exe cache get $modules
