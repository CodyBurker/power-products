#!/usr/bin/env bash
# Retry the n recorded in data/cert_range_failures.txt with a larger repair budget.
# Successful values are removed from the failure list.  Safe to run repeatedly.
set -euo pipefail
cd "$(dirname "$0")/.."
PY=.venv/bin/python
[ -x "$PY" ] || PY=python3
F=data/cert_range_failures.txt
[ -f "$F" ] || { echo "no failures recorded"; exit 0; }
TMP=$(mktemp)
trap 'rm -f "$TMP"' EXIT
while read -r n; do
  [ -n "$n" ] || continue
  if "$PY" scripts/cube_pack.py "$n" --timeout 300 --out-dir Certs; then
    echo "n=$n: recovered"
  else
    echo "n=$n: still failing"
    echo "$n" >> "$TMP"
  fi
done < <(sort -n -u "$F")
mv "$TMP" "$F"
