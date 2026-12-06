#!/usr/bin/env bash
# Verifies the complete Power Products conjecture:
#   1. the immutable specification PowerProducts.lean matches its recorded checksum,
#   2. `lake build PowerProductsFinal` succeeds (this builds every transitive dependency:
#      the PowerProducts library modules used and every certificate module under Certs/),
#   3. no proof placeholders or unsafe escapes in any file of the three libraries,
#   4. `PowerProducts.power_products_proven` has type `PowerProductConjecture` (checked by
#      elaborating `example : PowerProductConjecture := power_products_proven`) and its
#      transitive axioms are exactly among propext, Classical.choice, Quot.sound.
# Usage: scripts/check_final.sh          (needs `lake exe cache get` once on a fresh clone)
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f "$HOME/.elan/env" ] && source "$HOME/.elan/env"

fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== spec checksum"
grep ' PowerProducts.lean$' SHA256SUMS | sha256sum -c - || fail "PowerProducts.lean differs from SHA256SUMS"

echo "== lake build PowerProductsFinal"
lake build PowerProductsFinal

mapfile -t LIB < <(ls PowerProducts.lean PowerProductsFinal.lean; find PowerProducts Certs -name '*.lean' | sort)
echo "== placeholder scan (${#LIB[@]} files)"
if grep -nE '\b(sorry|admit|native_decide)\b|^\s*axiom\b|implemented_by|@\[extern' "${LIB[@]}" \
     | grep -vE '^\S+:[0-9]+:\s*(--|/-|-/)'; then
  fail "prohibited construct found"
fi

echo "== final theorem: type and transitive axioms"
AUDIT="$(mktemp --suffix=.lean)"; trap 'rm -f "$AUDIT"' EXIT
cat > "$AUDIT" <<'LEAN'
import PowerProductsFinal
open PowerProducts
example : PowerProductConjecture := power_products_proven
#print PowerProductConjecture
#check @power_products_proven
#print axioms power_products_proven
LEAN
OUT="$(lake env lean "$AUDIT")"
echo "$OUT"
echo "$OUT" | grep -q "power_products_proven : PowerProductConjecture" || fail "unexpected type"
echo "$OUT" | grep -q "'PowerProducts.power_products_proven' depends on axioms" || fail "no axiom report"
BAD="$(echo "$OUT" | grep -A3 "depends on axioms" | grep -oE '\[[^]]*\]' | tr -d '[],' | tr ' ' '\n' \
       | grep -vE '^(propext|Classical\.choice|Quot\.sound)?$' || true)"
[ -z "$BAD" ] || fail "non-standard axioms: $BAD"

echo "ALL FINAL CHECKS PASSED: PowerProducts.power_products_proven : PowerProductConjecture"
