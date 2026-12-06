#!/usr/bin/env bash
# Recover compact certificates from stored raw solutions (`data/cube_solutions`) and check them
# in the `Certs` library, block by block, committing and pushing after each block.
#
# For 1001..1791 every n already has a Python-verified stored solution; `scripts/extract_stored.py`
# recovers its cube structure, so no CP-SAT construction is needed (≈0.3 s per n).
#
# Usage: scripts/extract_blocks.sh [LO] [HI] [BLOCK]
set -uo pipefail
cd "$(dirname "$0")/.."
LO=${1:-1001}; HI=${2:-1791}; BLOCK=${3:-100}
PY=.venv/bin/python; [ -x "$PY" ] || PY=python3
BRANCH=$(git rev-parse --abbrev-ref HEAD)
[ "$BRANCH" = "cert/finite-range" ] || { echo "refusing to commit on $BRANCH" >&2; exit 1; }
source "$HOME/.elan/env" 2>/dev/null || true

commit_push() {
  flock .git/agent.lock bash -c "
    git add Certs data research/cert_range.md scripts lakefile.toml
    git commit -qm \"$1\"
    for i in 1 2 3 4; do
      git fetch -q origin && git merge -q --no-edit origin/$BRANCH 2>/dev/null || true
      git push -q origin HEAD:$BRANCH && exit 0
      sleep \$((2**i))
    done
    exit 1"
}

for ((lo=LO; lo<=HI; lo+=BLOCK)); do
  hi=$((lo+BLOCK-1)); [ $hi -gt $HI ] && hi=$HI
  echo "== block $lo..$hi $(date -u +%H:%M:%SZ)"
  t0=$(date +%s)
  if ! "$PY" scripts/extract_stored.py --range "$lo" "$hi" --out-dir Certs; then
    echo "n=$lo..$hi: recovery failed for some n" | tee -a data/cert_range_failures.txt
  fi
  "$PY" - "$lo" "$hi" <<'EOF'
import sys
from pathlib import Path
sys.path.insert(0, "scripts")
from cert_block import range_module
range_module(int(sys.argv[1]), int(sys.argv[2]), Path("Certs"))
EOF
  if ! lake build -j2 "Certs.Range${lo}_${hi}"; then
    echo "n=$lo..$hi: kernel check FAILED" | tee -a data/cert_range_failures.txt
    commit_push "certs: block $lo..$hi recovered (kernel check failed)" || true
    continue
  fi
  secs=$(( $(date +%s) - t0 ))
  bytes=$(du -cb Certs/N*.lean | tail -1 | cut -f1)
  printf '\n* Block %d..%d: recovered from stored solutions, kernel-checked, %ss, Certs total %s bytes.\n' \
    "$lo" "$hi" "$secs" "$bytes" >> research/cert_range.md
  commit_push "certs: recovered block $lo..$hi (kernel-checked)" || echo "push failed for $lo..$hi" >&2
done
