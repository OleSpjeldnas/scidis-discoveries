#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$ROOT/lean"

echo "==> Scanning Lean sources for forbidden constructs"
if grep -rnE '(\bsorry\b|\badmit\b|^\s*axiom\s|\bunsafe\s|\bimplemented_by\b|@\[extern|\bnative_decide\b|\bLean\.ofReduceBool\b|\bLean\.trustCompiler\b)' \
    "$LEAN_DIR/PosetConvergence.lean" "$LEAN_DIR/PosetConvergence"; then
  echo "ERROR: Forbidden construct found." >&2
  exit 1
fi
echo "Source scan clean."

echo "==> Building PosetConvergence"
lake -d "$LEAN_DIR" build PosetConvergence

echo "==> Running #print axioms audit"
AXIOM_OUT="$(lake -d "$LEAN_DIR" env lean "$LEAN_DIR/PosetConvergence/AxiomsCheck.lean" 2>&1)"
echo "$AXIOM_OUT"

if echo "$AXIOM_OUT" | grep -qE '(sorryAx|ofReduceBool|trustCompiler|nativeDecide|error:)'; then
  echo "ERROR: Unexpected axiom or error in audit output." >&2
  exit 1
fi

echo "==> PASS: PosetConvergence built cleanly with standard axioms only."
