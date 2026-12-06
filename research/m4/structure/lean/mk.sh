#!/usr/bin/env bash
# Compile LayoutW1 and W1Interfaces as modules (oleans in a scratch dir), then check W1Closed.
# Usage: research/m4/structure/lean/mk.sh [BUILD_DIR]
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="${1:-/tmp/claude-0/s/745849741750/scratchpad/w1build}"
mkdir -p "$OUT"
export PATH="$HOME/.elan/bin:$PATH"
cd /home/user/power-products
for m in LayoutW1 W1Interfaces TwinW1 W1U; do
  lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R '$HERE' -o '$OUT/$m.olean' '$HERE/$m.lean'" >/dev/null
done
lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R '$HERE' '$HERE/W1Closed.lean'"
