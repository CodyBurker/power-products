#!/usr/bin/env bash
# Pre-commit checks required by CHARTER.md §5:
#   1. the immutable specification still matches its recorded checksum,
#   2. `lake build` succeeds,
#   3. no proof placeholders or unsafe escapes in the verified library,
#   4. every theorem in the verified library depends only on Lean's standard axioms,
#   5. the (untrusted) Python certifier still runs.
# Usage: scripts/check.sh            (from anywhere inside the repository)
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f "$HOME/.elan/env" ] && source "$HOME/.elan/env"

fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== spec checksum"
grep ' PowerProducts.lean$' SHA256SUMS | sha256sum -c - || fail "PowerProducts.lean differs from SHA256SUMS"

echo "== lake build"
lake build

# The verified library: the root file plus anything under PowerProducts/ (research/scratch is excluded).
mapfile -t LIB < <(ls PowerProducts.lean; find PowerProducts -name '*.lean' 2>/dev/null | sort)

echo "== placeholder scan"
if grep -nE '\b(sorry|admit|native_decide)\b|^\s*axiom\b|implemented_by|@\[extern' "${LIB[@]}" \
     | grep -vE '^\S+:[0-9]+:\s*(--|/-|-/)'; then
  fail "prohibited construct found in the verified library"
fi

echo "== axiom audit"
AUDIT="$(mktemp --suffix=.lean)"; trap 'rm -f "$AUDIT"' EXIT
{
  for f in "${LIB[@]}"; do
    mod="${f%.lean}"; echo "import ${mod//\//.}"
  done
  # Fully qualified theorem names: the stack of enclosing namespaces (sections add nothing) + name.
  for f in "${LIB[@]}"; do
    awk '/^namespace /{st[++d]=$2} /^(noncomputable )?section/{st[++d]=""} /^end( |$)/{if(d>0)d--}
         /^(private )?theorem /{n=($1=="private")?$3:$2; p=""; for(i=1;i<=d;i++) if(st[i]!="") p=p st[i] "."; print "#print axioms " p n}' "$f"
  done
} > "$AUDIT"
OUT="$(lake env lean "$AUDIT")"
echo "$OUT"
BAD="$(echo "$OUT" | grep -oE '\[[^]]*\]' | tr -d '[],' | tr ' ' '\n' \
       | grep -vE '^(propext|Classical\.choice|Quot\.sound)?$' || true)"
[ -z "$BAD" ] || fail "non-standard axioms: $BAD"

echo "== python certifier (untrusted)"
PY=python3
[ -x .venv/bin/python ] && PY=.venv/bin/python
timeout 300 "$PY" certify_power_products.py > /dev/null

echo "ALL CHECKS PASSED"
