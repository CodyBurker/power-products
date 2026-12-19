#!/usr/bin/env bash
# Checks for the separate certificate library `PowerProductsCerts` (directory Certs/).
# Mirrors the rules of scripts/check.sh for that library only, so that `lake build` and
# scripts/check.sh stay fast:
#   1. `lake build PowerProductsCerts` succeeds,
#   2. no proof placeholders or unsafe escapes in Certs/,
#   3. every theorem in Certs/ depends only on propext, Classical.choice, Quot.sound.
# `decide +kernel` is allowed. Usage: scripts/check_certs.sh [MODULE ...]
# With no arguments every module under Certs/ is built and audited.
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f "$HOME/.elan/env" ] && source "$HOME/.elan/env"

fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== spec checksum"
grep ' PowerProducts.lean$' SHA256SUMS | sha256sum -c - || fail "PowerProducts.lean differs from SHA256SUMS"

echo "== lake build PowerProductsCerts"
if [ "$#" -gt 0 ]; then
  lake build "$@"
else
  lake build PowerProductsCerts
fi

if [ "$#" -gt 0 ]; then
  LIB=()
  for m in "$@"; do
    f="Certs/${m#Certs.}.lean"
    [ -f "$f" ] && LIB+=("$f")
  done
else
  mapfile -t LIB < <(find Certs -name '*.lean' 2>/dev/null | sort)
fi

[ "${#LIB[@]}" -gt 0 ] || fail "no Lean files to check"

echo "== placeholder scan"
if grep -nE '\b(sorry|admit|native_decide)\b|^\s*axiom\b|implemented_by|@\[extern' "${LIB[@]}" \
     | grep -vE '^\S+:[0-9]+:\s*(--|/-|-/)'; then
  fail "prohibited construct found in Certs/"
fi

echo "== axiom audit"
AUDIT="$(mktemp --suffix=.lean)"; trap 'rm -f "$AUDIT"' EXIT
{
  for f in "${LIB[@]}"; do
    mod="${f%.lean}"; echo "import ${mod//\//.}"
  done
  # Theorem names in Certs/ are at namespace PowerProducts with no sections.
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

echo "ALL CERT CHECKS PASSED"
