#!/usr/bin/env bash
# Produce certificate blocks in ascending order, committing and pushing after each block.
# Resumable: scripts/cert_block.py skips existing Certs/N<NNNNN>.lean files.
#
# Usage: scripts/cert_sweep.sh [LO] [HI] [BLOCK] [--check]
#   --check also builds the block's range module with `lake build` before committing.
set -uo pipefail
cd "$(dirname "$0")/.."
LO=${1:-1001}; HI=${2:-10000}; BLOCK=${3:-100}
CHECK=0; [ "${4:-}" = "--check" ] && CHECK=1
PY=.venv/bin/python; [ -x "$PY" ] || PY=python3
BRANCH=$(git rev-parse --abbrev-ref HEAD)
[ "$BRANCH" = "cert/finite-range" ] || { echo "refusing to commit on $BRANCH" >&2; exit 1; }

commit_push() {
  local msg="$1"
  flock .git/agent.lock bash -c "
    git add Certs data research/cert_range.md scripts lakefile.toml
    git commit -qm \"$msg\"
    for i in 1 2 3 4; do
      git fetch -q origin && git merge -q --no-edit origin/$BRANCH 2>/dev/null || true
      git push -q origin HEAD:$BRANCH && exit 0
      sleep \$((2**i))
    done
    exit 1"
}

for ((lo=LO; lo<=HI; lo+=BLOCK)); do
  hi=$((lo+BLOCK-1)); [ $hi -gt $HI ] && hi=$HI
  echo "== block $lo..$hi"
  OUT=$("$PY" scripts/cert_block.py "$lo" "$hi" --timeout 120)
  echo "$OUT"
  if [ $CHECK -eq 1 ]; then
    if ! lake build $(echo "$OUT" | "$PY" -c 'import json,sys
d=json.load(sys.stdin)
for m in d["modules"]:
    print("Certs." + m.rsplit("/",1)[-1][:-5])'); then
      echo "n=$lo..$hi: kernel check FAILED (block committed as unverified)" | tee -a data/cert_range_failures.txt
      commit_push "certs: block $lo..$hi (generated, kernel check failed)" || true
      continue
    fi
    STATUS="kernel-checked"
  else
    STATUS="generated+exact-Python-verified"
  fi
  printf '\n* Block %d..%d: %s. %s\n' "$lo" "$hi" "$STATUS" "$(date -u +%H:%MZ)" >> research/cert_range.md
  commit_push "certs: block $lo..$hi ($STATUS)" || echo "commit/push failed for block $lo..$hi" >&2
done
