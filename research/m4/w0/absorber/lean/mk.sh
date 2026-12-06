#!/usr/bin/env bash
# Compile FloatLadder as a module (olean in a scratch dir), then check the given file (default PoolLadder).
# Usage: research/m4/w0/absorber/lean/mk.sh [File.lean]
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="${OUT:-/tmp/claude-0/s/745849741750/scratchpad/plbuild}"
F="${1:-PoolLadder.lean}"
mkdir -p "$OUT"
export PATH="$HOME/.elan/bin:$PATH"
cd /home/user/power-products
if [ ! -f "$OUT/FloatLadder.olean" ] || [ "$HERE/FloatLadder.lean" -nt "$OUT/FloatLadder.olean" ]; then
  lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R '$HERE' -o '$OUT/FloatLadder.olean' '$HERE/FloatLadder.lean'" >/dev/null
fi
if [ ! -f "$OUT/RunTable.olean" ] || [ "$HERE/RunTable.lean" -nt "$OUT/RunTable.olean" ]; then
  lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R '$HERE' -o '$OUT/RunTable.olean' '$HERE/RunTable.lean'" >/dev/null
fi
timeout 1200 lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R '$HERE' '$HERE/$F'"
