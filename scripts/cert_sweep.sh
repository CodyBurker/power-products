#!/usr/bin/env bash
# Produce certificate blocks in ascending order, Lean-checking each block BEFORE it is recorded
# as certified, and committing/pushing after every block.
#
# Usage: scripts/cert_sweep.sh [LO] [HI] [BLOCK] [--no-check]
#   Lean checking is ON by default: each block's range modules are built with `lake build` and
#   then passed through `scripts/check_certs.sh` (placeholder scan + axiom audit). Pass
#   `--no-check` only for throwaway generation; such blocks are recorded as unverified.
#
# Status is appended to data/cert_status.csv:
#   timestamp,lo,hi,generated,failed,lean,audit,seconds
# `scripts/cert_status.py` derives the highest contiguous Lean-certified n and, separately, the
# highest contiguous Python-verified n.
set -uo pipefail
cd "$(dirname "$0")/.."
LO=${1:-1001}; HI=${2:-10000}; BLOCK=${3:-100}
CHECK=1
for a in "$@"; do [ "$a" = "--no-check" ] && CHECK=0; [ "$a" = "--check" ] && CHECK=1; done
PY=.venv/bin/python; [ -x "$PY" ] || PY=python3
BRANCH=$(git rev-parse --abbrev-ref HEAD)
[ "$BRANCH" = "cert/finite-range" ] || { echo "refusing to commit on $BRANCH" >&2; exit 1; }
CSV=data/cert_status.csv
mkdir -p data
[ -f "$CSV" ] || echo "timestamp,lo,hi,generated,failed,lean,audit,seconds" > "$CSV"

commit_push() {
  local msg="$1"
  flock .git/agent.lock bash -c "
    git add .gitignore Certs data research/cert_range.md scripts lakefile.toml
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
  JSON=$(echo "$OUT" | tail -1)
  GENERATED=$("$PY" -c 'import json,sys; d=json.load(sys.stdin); print(d["ok"])' <<<"$JSON" 2>/dev/null || echo 0)
  FAILED=$("$PY" -c 'import json,sys; d=json.load(sys.stdin); print(len(d["failed"]))' <<<"$JSON" 2>/dev/null || echo "$BLOCK")
  SECS=$("$PY" -c 'import json,sys; d=json.load(sys.stdin); print(d["seconds"])' <<<"$JSON" 2>/dev/null || echo 0)
  MODS=$(echo "$JSON" | "$PY" -c 'import json,sys
d=json.load(sys.stdin)
print(" ".join("Certs." + m.rsplit("/",1)[-1][:-5] for m in d["modules"]))' 2>/dev/null || true)

  # Build the block's certificate modules one at a time before the range theorem.  One Lean
  # process peaks near 2-3 GB and `lake build` parallelises across cores; building 100 modules at
  # once on a 9 GB machine swaps or OOMs.  (Lake 5.0.0 has no -j flag.)
  NS=$(echo "$JSON" | "$PY" -c 'import json,sys
d=json.load(sys.stdin)
print(" ".join(str(n) for a,b in d["runs"] for n in range(a,b+1)))' 2>/dev/null || true)

  LEAN=0; AUDIT="skipped"
  if [ "$CHECK" -eq 1 ] && [ -n "${MODS:-}" ]; then
    : >/tmp/cert_block_build.log
    PRE=0
    for n in ${NS:-}; do
      if ! lake build "Certs.N$(printf '%05d' "$n")" >>/tmp/cert_block_build.log 2>&1; then
        PRE=1; echo "n=$n: kernel check FAILED" | tee -a data/cert_range_failures.txt; break
      fi
    done
    if [ "$PRE" -eq 0 ] && lake build $MODS >>/tmp/cert_block_build.log 2>&1 \
       && scripts/check_certs.sh $MODS >/tmp/cert_block_audit.log 2>&1; then
      LEAN=1; AUDIT="ok"
      # Keep the chained top-level theorem current; a broken chain must not be recorded as
      # certified.
      if ! "$PY" scripts/make_upto.py >>/tmp/cert_block_build.log 2>&1 \
         || ! lake build Certs.UpTo >>/tmp/cert_block_build.log 2>&1; then
        LEAN=0; AUDIT="FAILED (UpTo chain)"
      fi
    else
      LEAN=0; AUDIT="FAILED"
    fi
    if [ "$LEAN" -ne 1 ]; then
      echo "n=$lo..$hi: Lean check FAILED (see /tmp/cert_block_build.log, /tmp/cert_block_audit.log)" | tee -a data/cert_range_failures.txt
    fi
  fi

  echo "$(date -u +%Y-%m-%dT%H:%M:%SZ),$lo,$hi,$GENERATED,$FAILED,$LEAN,$AUDIT,$SECS" >> "$CSV"
  "$PY" scripts/cert_status.py --md > data/cert_status_summary.md 2>/dev/null || true
  M=$("$PY" scripts/cert_status.py | "$PY" -c 'import json,sys; print(json.load(sys.stdin)["lean_certified_contiguous"])' 2>/dev/null || echo "?")
  printf '\n* Block %d..%d: %s. Highest contiguous Lean-certified n = %s (%s)\n' \
    "$lo" "$hi" "$([ "$LEAN" -eq 1 ] && echo lean-certified || echo 'generated, not Lean-certified')" "$M" "$(date -u +%H:%MZ)" >> research/cert_range.md

  if [ "$LEAN" -eq 1 ]; then
    commit_push "certs: block $lo..$hi (Lean-certified, M=$M)"
  else
    commit_push "certs: block $lo..$hi (generated, not Lean-certified)"
  fi
done
