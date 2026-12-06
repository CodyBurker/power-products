#!/usr/bin/env bash
# Compile one module of research/m4/lean/M4/ against master's built library (main checkout),
# writing its .olean to research/m4/lean/.build so later M4 modules can import it.
# Usage: research/m4/lean/mk.sh Interfaces     (compiles M4/Interfaces.lean as module M4.Interfaces)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MAIN=/home/user/power-products
mod="$1"
mkdir -p "$HERE/.build/M4"
export PATH="$HOME/.elan/bin:$PATH"
cd "$MAIN"
lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$HERE/.build\" lean -R '$HERE' -o '$HERE/.build/M4/$mod.olean' '$HERE/M4/$mod.lean'"
