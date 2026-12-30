#!/bin/sh
# Rebuild the concrete proof from the rule DAG and replay the independent checks.
set -eu
root=$(cd "$(dirname "$0")" && pwd)
cd "$root"
scratch=$(mktemp -d "$root/.replay.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
export TMPDIR="$scratch" PYTHONDONTWRITEBYTECODE=1
p=${PYTHON:-python3}
cxx=${CXX:-clang++}
"$p" -I verify_tree.py starts.txt.gz
"$p" -I check_dag.py proof.dag
for f in expand quantize tree; do
    "$cxx" -std=c++20 -O3 "$f.cpp" -o "$scratch/$f"
done
"$scratch/expand" proof.dag > "$scratch/raw"
"$scratch/quantize" < "$scratch/raw" > "$scratch/coordinates"
"$scratch/tree" < "$scratch/coordinates"
gzip -dc starts.txt.gz > "$scratch/recorded"
cmp "$scratch/coordinates" "$scratch/recorded"
echo 'All checks passed. The rebuilt preorder agrees byte for byte.'
