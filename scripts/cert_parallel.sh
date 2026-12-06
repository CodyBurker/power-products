#!/usr/bin/env bash
# Parallel certificate generation with serial Lean verification.
#
# Generation (CP-SAT, ~40-130 s per n) is the bottleneck, so K workers build disjoint blocks
# concurrently. Each finished block is then built and axiom-audited by scripts/check_certs.sh
# before being recorded in data/cert_status.csv and committed — verification is never batched.
#
# Usage: scripts/cert_parallel.sh [K] [LO] [HI] [BLOCK]
set -uo pipefail
cd "$(dirname "$0")/.."
K=${1:-4}; LO=${2:-1792}; HI=${3:-10000}; BLOCK=${4:-100}
PY=.venv/bin/python; [ -x "$PY" ] || PY=python3
Q=data/queue; mkdir -p "$Q"
CSV=data/cert_status.csv
[ -f "$CSV" ] || echo "timestamp,lo,hi,generated,failed,lean,audit,seconds" > "$CSV"
BRANCH=$(git rev-parse --abbrev-ref HEAD)

gen() {
  local lo=$1 hi=$2
  "$PY" scripts/cert_block.py "$lo" "$hi" --timeout ${CERT_TIMEOUT:-120} > "$Q/gen_${lo}_${hi}.log" 2>&1
  echo $? > "$Q/done_${lo}_${hi}"
}

echo "== generating $LO..$HI with $K workers, block $BLOCK"
pids=()
for ((lo=LO; lo<=HI; lo+=BLOCK)); do
  hi=$((lo+BLOCK-1)); [ $hi -gt $HI ] && hi=$HI
  [ -f "$Q/done_${lo}_${hi}" ] && continue
  while [ "${#pids[@]}" -ge "$K" ]; do
    wait -n 2>/dev/null || true
    live=()
    for p in "${pids[@]}"; do kill -0 "$p" 2>/dev/null && live+=("$p"); done
    pids=("${live[@]}")
  done
  gen "$lo" "$hi" &
  pids+=($!)
done
wait
echo "== generation complete; verifying blocks in order"

for ((lo=LO; lo<=HI; lo+=BLOCK)); do
  hi=$((lo+BLOCK-1)); [ $hi -gt $HI ] && hi=$HI
  LOG="$Q/gen_${lo}_${hi}.log"; [ -f "$LOG" ] || continue
  JSON=$(tail -1 "$LOG")
  GENERATED=$("$PY" -c 'import json,sys; d=json.load(sys.stdin); print(d["ok"])' <<<"$JSON" 2>/dev/null || echo 0)
  FAILED=$("$PY" -c 'import json,sys; d=json.load(sys.stdin); print(len(d["failed"]))' <<<"$JSON" 2>/dev/null || echo "$BLOCK")
  SECS=$("$PY" -c 'import json,sys; d=json.load(sys.stdin); print(d["seconds"])' <<<"$JSON" 2>/dev/null || echo 0)
  MODS=$(echo "$JSON" | "$PY" -c 'import json,sys
d=json.load(sys.stdin)
print(" ".join("Certs." + m.rsplit("/",1)[-1][:-5] for m in d["modules"]))' 2>/dev/null || true)
  LEAN=0; AUDIT="skipped"
  if [ -n "${MODS:-}" ]; then
    if lake build $MODS >/tmp/cert_par_build_${lo}.log 2>&1 && scripts/check_certs.sh $MODS >/tmp/cert_par_audit_${lo}.log 2>&1; then
      LEAN=1; AUDIT="ok"
    else
      AUDIT="FAILED"; echo "$lo..$hi" >> data/cert_range_failures.txt
    fi
  fi
  echo "$(date -u +%Y-%m-%dT%H:%M:%SZ),$lo,$hi,$GENERATED,$FAILED,$LEAN,$AUDIT,$SECS" >> "$CSV"
  "$PY" scripts/cert_status.py --md > data/cert_status_summary.md 2>/dev/null || true
  M=$("$PY" scripts/cert_status.py | "$PY" -c 'import json,sys; print(json.load(sys.stdin)["lean_certified_contiguous"])' 2>/dev/null || echo "?")
  printf '\n* Block %d..%d: %s. Highest contiguous Lean-certified n = %s (%s)\n' \
    "$lo" "$hi" "$([ "$LEAN" -eq 1 ] && echo lean-certified || echo 'generated, not Lean-certified')" "$M" "$(date -u +%H:%MZ)" >> research/cert_range.md
  flock .git/agent.lock bash -c "
    git add .gitignore Certs data research/cert_range.md scripts lakefile.toml 2>/dev/null
    git commit -qm 'certs: block $lo..$hi ($([ "$LEAN" -eq 1 ] && echo Lean-certified || echo unverified), M=$M)'
    git push -q origin HEAD:$BRANCH" || echo "commit/push failed for $lo..$hi" >&2
done
echo "== done; M = $("$PY" scripts/cert_status.py)"
