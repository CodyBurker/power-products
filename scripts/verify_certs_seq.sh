#!/usr/bin/env bash
# Sequentially kernel-check individual certificate modules and then their block range theorem.
# `lake build` here has no `-j` option, and the default parallelism would run ~10 Lean processes
# at ~2-3 GB each; this machine has 9 GB.  So build one module at a time.
#
# Usage: scripts/verify_certs_seq.sh [LO] [HI] [BLOCK]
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
  echo "== verify $lo..$hi $(date -u +%H:%M:%SZ)"
  t0=$(date +%s)
  bad=""
  for ((n=lo; n<=hi; n++)); do
    mod="Certs.N$(printf '%05d' "$n")"
    if ! lake build "$mod" > /tmp/verify_last.log 2>&1; then
      bad="$bad $n"
      tail -3 /tmp/verify_last.log
    fi
  done
  if [ -n "$bad" ]; then
    echo "n=$lo..$hi: kernel check FAILED:$bad" | tee -a data/cert_range_failures.txt
    commit_push "certs: block $lo..$hi verification (failures:$bad)" || true
    continue
  fi
  if ! "$PY" - "$lo" "$hi" <<'EOF'
import sys
from pathlib import Path
sys.path.insert(0, "scripts")
from cert_block import range_module
range_module(int(sys.argv[1]), int(sys.argv[2]), Path("Certs"))
EOF
  then
    echo "n=$lo..$hi: could not write range module" >> data/cert_range_failures.txt
  fi
  if ! lake build "Certs.Range${lo}_${hi}" >> /tmp/verify_last.log 2>&1; then
    echo "n=$lo..$hi: range theorem FAILED" | tee -a data/cert_range_failures.txt
    tail -5 /tmp/verify_last.log
    commit_push "certs: block $lo..$hi range theorem failed" || true
    continue
  fi
  secs=$(( $(date +%s) - t0 ))
  printf '\n* Block %d..%d: recovered from stored solutions, kernel-checked individually and as `solution_of_range_%d_%d`, %ss.\n' \
    "$lo" "$hi" "$lo" "$hi" "$secs" >> research/cert_range.md
  commit_push "certs: recovered block $lo..$hi (kernel-checked)" || echo "push failed for $lo..$hi" >&2
done
