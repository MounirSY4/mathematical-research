#!/usr/bin/env bash
# Run from the repository root with "lake env bash scripts/verify.sh".
set -euo pipefail
shopt -s nullglob
files=(results/*/*.lean)
if (( $# )); then files=("$@"); fi
if (( ! ${#files[@]} )); then echo "No Lean sources found." >&2; exit 1; fi
mkdir -p .lake/checks
run=$(mktemp -d "$PWD/.lake/checks/run.XXXXXXXX")
printf 'Logs: %s\n' "$run"
lean --version
total=0
for source in "${files[@]}"; do
    name=$(basename "$source" .lean)
    dir="$run/$name"
    mkdir "$dir"
    printf 'Checking %s\n' "$source"
    cp "$source" "$dir/$name.lean"
    expected=$(awk '/^#print axioms / {n++} END {print n+0}' "$source")
    if (( ! expected )); then echo "Missing axiom audit in $source" >&2; exit 1; fi
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' "$source"; then
        echo "Review forbidden proof commands in $source" >&2
        exit 1
    fi
    (
        cd "$dir"
        export LEAN_PATH="$PWD:$LEAN_PATH"
        lean -j3 -DwarningAsError=true -o "$name.olean" "$name.lean" > build.log 2>&1 || {
            tail -80 build.log >&2
            exit 1
        }
        # Each emitted report must use only the three permitted foundations.
        awk -v expected="$expected" '
          /does not depend on any axioms$/ { seen++; next }
          /depends on axioms:/ {
            seen++
            sub(/^.*depends on axioms: /, "")
            while ($0 !~ /\]$/ && (getline more) > 0) $0 = $0 more
            gsub(/[[:space:]]+/, " ")
            if ($0 !~ /^\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/) {
              print "Unexpected dependency:", $0
              bad=1
            }
          }
          END {
            if (seen != expected) {print "Expected", expected, "reports, found", seen+0; bad=1}
            if (bad) exit 1
          }' build.log
        leanchecker --fresh -v "$name" 2>&1 | tee replay.log
        grep -Fq "replaying $name with --fresh" replay.log
    )
    total=$((total+expected))
    printf 'Passed %s (%d axiom reports)\n' "$name" "$expected"
done
if (( ${#files[@]} == 1 )); then exit 0; fi
printf 'Passed %d files, %d axiom reports and %d fresh replays.\n' "${#files[@]}" "$total" "${#files[@]}"
