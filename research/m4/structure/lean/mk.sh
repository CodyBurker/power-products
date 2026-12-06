#!/usr/bin/env bash
# Compile the W1 modules (oleans in a scratch dir, skipped when up to date), then check a file
# (default W1Closed.lean).
# Usage: research/m4/structure/lean/mk.sh [File.lean] ; OUT=dir overrides the build dir.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="${OUT:-/tmp/claude-0/s/745849741750/scratchpad/w1build}"
F="${1:-W1Closed.lean}"
mkdir -p "$OUT"
export PATH="$HOME/.elan/bin:$PATH"
cd /home/user/power-products
for m in LayoutW1 W1Interfaces TwinW1 RunTable ERun W1U FloatLadder PoolLadder CellsP LadW1 W1Closed; do
  [ -f "$HERE/$m.lean" ] || continue
  [ "$HERE/$m.lean" = "$HERE/$F" ] && continue
  if [ ! -f "$OUT/$m.olean" ] || [ "$HERE/$m.lean" -nt "$OUT/$m.olean" ]; then
    echo "== $m"
    lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R '$HERE' -o '$OUT/$m.olean' '$HERE/$m.lean'" | grep -v "depends on axioms" || true
  fi
done
lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R '$HERE' '$HERE/$F'"
