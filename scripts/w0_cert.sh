#!/usr/bin/env bash
# W0 certification pipeline: generate (fast) -> emit full-list certificates -> Lean check ->
# axiom audit -> ledger -> aggregate -> commit/push, one small batch at a time.
#
# Generation and certification are separate stages; verification starts as soon as the first
# batch is generated. Run several instances over disjoint ranges for parallelism.
#
# Usage: scripts/w0_cert.sh LO HI [BATCH] [LAKE_JOBS]
set -uo pipefail
cd "$(dirname "$0")/.."
LO=${1:-1794}; HI=${2:-5397}; BATCH=${3:-25}; JOBS=${4:-1}
PY=.venv/bin/python; [ -x "$PY" ] || PY=python3
CSV=data/cert_status.csv
BRANCH=$(git rev-parse --abbrev-ref HEAD)
[ -f "$CSV" ] || echo "timestamp,lo,hi,generated,failed,lean,audit,seconds" > "$CSV"

for ((lo=LO; lo<=HI; lo+=BATCH)); do
  hi=$((lo+BATCH-1)); [ $hi -gt $HI ] && hi=$HI
  if awk -F, -v lo="$lo" -v hi="$hi" '$2==lo && $3==hi && $6==1 && $7=="ok"{f=1} END{exit !f}' "$CSV"; then
    continue
  fi
  echo "== batch $lo..$hi ($(date -u +%H:%M:%SZ))"
  # stage 1: generate (untrusted, each solution exactly verified before writing)
  W0_DIR=${W0_DIR:-/home/cody/src/pp-m4/research/m4/structure} \
    "$PY" scripts/w0_generate.py "$lo" "$hi" >/tmp/w0gen_${lo}.log 2>&1
  # stage 2: emit certificates from the stored solutions
  OUT=$("$PY" scripts/cert_block.py "$lo" "$hi" --timeout 60)
  JSON=$(echo "$OUT" | tail -1)
  GEN=$("$PY" -c 'import json,sys;print(json.load(sys.stdin)["ok"])' <<<"$JSON" 2>/dev/null || echo 0)
  FAILED=$("$PY" -c 'import json,sys;print(len(json.load(sys.stdin)["failed"]))' <<<"$JSON" 2>/dev/null || echo "$BATCH")
  MODS=$(echo "$JSON" | "$PY" -c 'import json,sys
d=json.load(sys.stdin)
print(" ".join("Certs."+m.rsplit("/",1)[-1][:-5] for m in d["modules"]))' 2>/dev/null || true)

  LEAN=0; AUDIT=skipped
  if [ -n "${MODS:-}" ]; then
    BUILD_OK=1
    : > /tmp/w0build_${lo}.log
    exec 8>/tmp/w0-lake.lock
    flock 8
    for m in $MODS; do
      lake build "$m" >>/tmp/w0build_${lo}.log 2>&1 || BUILD_OK=0
    done
    if [ "$BUILD_OK" -eq 1 ] && scripts/check_certs.sh $MODS >/tmp/w0audit_${lo}.log 2>&1; then
      LEAN=1; AUDIT=ok
    else
      AUDIT=FAILED; echo "$lo..$hi" >> data/cert_range_failures.txt
    fi
    flock -u 8
  fi
  echo "$(date -u +%Y-%m-%dT%H:%M:%SZ),$lo,$hi,$GEN,$FAILED,$LEAN,$AUDIT,0" >> "$CSV"

  # aggregate theorem: rebuild, compile, audit
  "$PY" scripts/make_upto.py >/tmp/w0upto_${lo}.log 2>&1 || true
  if lake build Certs.UpTo >>/tmp/w0upto_${lo}.log 2>&1 && scripts/check_certs.sh Certs.UpTo >>/tmp/w0upto_${lo}.log 2>&1; then
    AGG=ok
  else
    AGG=FAILED
  fi
  M=$("$PY" scripts/cert_status.py | "$PY" -c 'import json,sys;print(json.load(sys.stdin)["lean_certified_contiguous"])' 2>/dev/null || echo '?')
  printf '\n* Batch %d..%d: %s, aggregate %s, M_lean=%s (%s)\n' "$lo" "$hi" "$([ "$LEAN" -eq 1 ] && echo Lean-certified || echo unverified)" "$AGG" "$M" "$(date -u +%H:%MZ)" >> research/cert_range.md

  STATUS=$([ "$LEAN" -eq 1 ] && echo Lean-certified || echo unverified)
  MSG="certs: W0 batch $lo..$hi ($STATUS, M=$M)"
  flock .git/agent.lock bash -c "git add -A && git commit -qm \"$MSG\" && git push -q origin HEAD:$BRANCH" \
    || echo "commit/push failed for $lo..$hi" >&2
done
