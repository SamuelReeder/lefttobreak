#!/usr/bin/env bash
# Regenerates all build outputs (not committed) and runs every check.
# env: ZKE (zk-email-verify checkout @066c8742), ZKDEPS (node_modules with circomlib 2.0.5), PY (python with z3), OUT (build dir)
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
: "${ZKE:?path to zk-email-verify}" "${ZKDEPS:?path to node_modules}" "${PY:=python3}" "${OUT:=$HERE/build}"
mkdir -p "$OUT"
for c in b64decode32 b64lookup; do
  circom "$HERE/circuits/$c.circom" --r1cs --sym --wasm -o "$OUT" -l "$ZKE/packages/circuits" -l "$ZKDEPS"
done
cd "$HERE/scripts"
"$PY" -u lookup_z3.py "$OUT/b64lookup.r1cs" "$OUT/b64lookup.sym"
"$PY" -u replay.py "$OUT"
"$PY" -u decode_z3.py "$OUT/b64decode32.r1cs" "$OUT/b64decode32.sym"
