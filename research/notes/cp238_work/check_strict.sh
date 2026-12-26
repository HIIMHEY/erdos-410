#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned Lake environment. The optional argument is the
# absolute path to a local axiom and statement check.
status=0
check_source() {
    local source_file=$1 exit_code
    printf 'Checking %s\n' "$source_file"
    if lean -DautoImplicit=false -DwarningAsError=true "$source_file"; then
        printf 'PASS %s\n' "$source_file"
    else
        exit_code=$?
        printf 'FAIL %s exit=%d\n' "$source_file" "$exit_code"
        status=1
    fi
}

for source_file in Research410/Lemmas/CP238*.lean; do
    check_source "$source_file"
done
if [[ $# -gt 0 ]]; then
    check_source "$1"
fi
exit "$status"
