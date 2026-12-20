#!/usr/bin/env bash
# Audit of the Lean development of "coins, crumbs, change" (Agent K's design B): `Coins/` on top of
# `LN/` and the generic files of `FC/`; modelled on scripts/check_free6.sh. Fails unless:
#   (a) the immutable spec matches SHA256SUMS, the existing proof (PowerProducts.lean,
#       PowerProducts/, Certs/, PowerProductsFinal.lean) is identical to origin/master, and the
#       frame LN/ is identical to origin/exp/slide-lean;
#   (b) the modules of Coins/ build (and, with --full, the library PowerProductsCoins, which
#       needs the certificate library for 3 <= n <= 4095);
#   (c) no sorry / admit / native_decide / axiom declarations / implemented_by / @[extern] /
#       unsafe / partial def in Coins/**, in the FC files it uses and in PowerProductsCoins.lean
#       (comments, docstrings and string literals are stripped before the scan);
#   (d) Coins/ and the FC files it uses import only Coins/, those FC files, LN/ (no Slide/, no
#       Free6/); `#print axioms` of the main theorems and of every theorem of these files shows
#       only propext, Classical.choice, Quot.sound.
# It then reports (e) which of the five obligations of Coins/Spec.lean are proved (a theorem
# `Coins.<name>_obl` whose type is checked against the obligation) and which are OPEN. With
# --closed it fails if an obligation is open or `Coins.coins_solutions` is missing.
# Usage: scripts/check_coins.sh [--full] [--closed]
# Never run `lake update` / `lake clean`; if Lake starts compiling Mathlib, stop.
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f "$HOME/.elan/env" ] && source "$HOME/.elan/env"
export PATH="$HOME/.elan/bin:$PATH"

MAIN_THEOREMS=(
  PowerProducts.FC.solution_of_inventory_offset
  PowerProducts.FC.solution_of_crumbs
  PowerProducts.FC.solution_of_crumbs_unsorted
  PowerProducts.Coins.solution_of_specs
  PowerProducts.Coins.coins_of_obligations
)
# obligation Prop : theorem that proves it
OBLIGATIONS=(CountObl:count_obl PositionObl:position_obl CapacityObl:capacity_obl
  CoverObl:cover_obl BalanceObl:balance_obl)
FC_USED=(FC/Frame.lean FC/Crumbs.lean FC/Shed.lean FC/Greedy.lean)
FULL_THEOREMS=(PowerProducts.power_products_coins)

FULL=0; CLOSED=0
for a in "$@"; do
  case "$a" in --full) FULL=1;; --closed) CLOSED=1;; *) echo "unknown option $a" >&2; exit 2;; esac
done
fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== (a) spec checksum, untouched existing proof, untouched frame"
grep ' PowerProducts.lean$' SHA256SUMS | sha256sum -c - || fail "PowerProducts.lean differs from SHA256SUMS"
git fetch -q origin master exp/slide-lean 2>/dev/null || echo "   (warning: could not fetch origin; using local refs)"
git diff --quiet origin/master -- PowerProducts.lean PowerProducts Certs PowerProductsFinal.lean \
  || fail "the existing proof differs from origin/master"
git diff --quiet origin/exp/slide-lean -- LN || fail "the frame LN/ differs from origin/exp/slide-lean"
if [ -n "$(git status --porcelain -- PowerProducts.lean PowerProducts Certs PowerProductsFinal.lean LN FC Coins PowerProductsCoins.lean)" ]; then
  fail "uncommitted changes (existing proof, LN, FC or Coins)"
fi
echo "   ok: existing proof identical to origin/master ($(git rev-parse --short origin/master)); LN/ identical to origin/exp/slide-lean ($(git rev-parse --short origin/exp/slide-lean))"

mapfile -t BD < <(git ls-files 'Coins/*.lean' | sort)
[ "${#BD[@]}" -gt 0 ] || fail "no Coins files"
MODS=(); for f in "${BD[@]}"; do m="${f%.lean}"; MODS+=("${m//\//.}"); done
SRC=("${FC_USED[@]}" "${BD[@]}")

echo "== (b) build"
BLOG="$(nice -n 10 lake build "${MODS[@]}" 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build (Coins modules)"; }
echo "   ok: ${#MODS[@]} modules of Coins/"
if [ "$FULL" = 1 ]; then
  BLOG="$(nice -n 10 lake build PowerProductsCoins 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build PowerProductsCoins"; }
  echo "   ok: PowerProductsCoins"
fi

echo "== (c) placeholder scan"
SCAN=("${SRC[@]}")
[ -f PowerProductsCoins.lean ] && SCAN+=(PowerProductsCoins.lean)
python3 - "${SCAN[@]}" <<'PY' || fail "prohibited construct found"
import re, sys
def strip(src):
    """Remove (nested) block comments/docstrings, line comments and string literals, keep newlines."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if depth:
            if src.startswith('/-', i): depth += 1; i += 2
            elif src.startswith('-/', i): depth -= 1; i += 2
            else:
                if src[i] == '\n': out.append('\n')
                i += 1
        elif src.startswith('/-', i): depth = 1; i += 2
        elif src.startswith('--', i):
            while i < n and src[i] != '\n': i += 1
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == '\\' else 1
            i += 1
        else:
            out.append(src[i]); i += 1
    return ''.join(out)
BAD = re.compile(r'\b(sorry|admit|native_decide|implemented_by|unsafe)\b|@\[\s*extern\b'
                 r'|^\s*(private\s+|protected\s+|noncomputable\s+)*axiom\b|\bpartial\s+def\b', re.M)
found = False
for f in sys.argv[1:]:
    for k, line in enumerate(strip(open(f, encoding='utf-8').read()).split('\n'), 1):
        if BAD.search(line):
            print(f"{f}:{k}: {line.strip()}"); found = True
sys.exit(1 if found else 0)
PY
echo "   ok: ${#SCAN[@]} files clean"

echo "== (d) imports and axiom audit"
BADIMP="$(grep -HnE '^import ' "${SRC[@]}" | grep -vE 'import (Coins\.[A-Za-z]+|FC\.(Frame|Crumbs|Shed|Greedy)|LN\.[A-Za-z0-9]+)$' || true)"
[ -z "$BADIMP" ] || { echo "$BADIMP"; fail "Coins/ (or an FC file it uses) imports something outside Coins/, FC generic, LN/"; }
BADLN="$(grep -HnE '^import ' LN/*.lean | grep -vE 'import (LN\.[A-Za-z0-9]+|PowerProducts(\.[A-Za-z0-9.]+)?|Mathlib(\.[A-Za-z0-9.]+)?)$' || true)"
[ -z "$BADLN" ] || { echo "$BADLN"; fail "LN/ imports something outside LN/, PowerProducts, Mathlib"; }
echo "   ok: imports stay inside Coins/, FC/{Frame,Crumbs,Shed,Greedy}, LN/ (no Slide/, no Free6/)"

AUDIT="$(mktemp --suffix=.lean)"; trap 'rm -f "$AUDIT"' EXIT
PROVED=(); OPEN=()
for o in "${OBLIGATIONS[@]}"; do
  P="${o%%:*}"; T="${o##*:}"
  if grep -qE "^theorem $T\b" "${BD[@]}"; then PROVED+=("$o"); else OPEN+=("$P"); fi
done
HAVE_FINAL=0; grep -qE "^theorem coins_solutions\b" "${BD[@]}" && HAVE_FINAL=1
{
  for m in "${MODS[@]}"; do echo "import $m"; done
  [ "$FULL" = 1 ] && echo "import PowerProductsCoins"
  for o in "${PROVED[@]}"; do
    echo "example : PowerProducts.Coins.${o%%:*} := PowerProducts.Coins.${o##*:}"
    echo "#print axioms PowerProducts.Coins.${o##*:}"
  done
  if [ "$HAVE_FINAL" = 1 ]; then
    echo "example : ∀ n, 4096 ≤ n → Nonempty (PowerProducts.Solution n) := PowerProducts.Coins.coins_solutions"
    echo "#print axioms PowerProducts.Coins.coins_solutions"
  fi
  for t in "${MAIN_THEOREMS[@]}"; do echo "#print axioms $t"; done
  if [ "$FULL" = 1 ]; then
    echo "example : PowerProducts.PowerProductConjecture := PowerProducts.power_products_coins"
    for t in "${FULL_THEOREMS[@]}"; do echo "#print axioms $t"; done
  fi
  for f in "${SRC[@]}"; do
    awk '/^namespace /{st[++d]=$2} /^(noncomputable )?section/{st[++d]=""} /^end( |$)/{if(d>0)d--}
         /^theorem /{p=""; for(i=1;i<=d;i++) if(st[i]!="") p=p st[i] "."; print "#print axioms " p $2}' "$f"
  done
} | awk '!seen[$0]++' > "$AUDIT"
OUT="$(lake env lean "$AUDIT" 2>&1)" || { echo "$OUT" | tail -30; fail "axiom audit file does not compile"; }
SHOW=("${MAIN_THEOREMS[@]}"); [ "$FULL" = 1 ] && SHOW+=("${FULL_THEOREMS[@]}")
for t in "${SHOW[@]}"; do echo "$OUT" | grep -F "'$t'" || fail "main theorem $t missing"; done
NTH="$(echo "$OUT" | grep -c "depends on axioms\|does not depend on any axioms" || true)"
BAD="$(echo "$OUT" | tr '\n' ' ' | grep -oE '\[[^]]*\]' | tr -d '[],' | tr ' ' '\n' \
       | grep -vE '^(propext|Classical\.choice|Quot\.sound)?$' || true)"
[ -z "$BAD" ] || { echo "$OUT" | grep -E "$(echo $BAD | tr ' ' '|')"; fail "non-standard axioms: $BAD"; }
echo "   ok: $NTH theorems, axioms within {propext, Classical.choice, Quot.sound}"

echo "== (e) obligations"
for o in "${PROVED[@]}"; do
  echo "$OUT" | grep -qF "'PowerProducts.Coins.${o##*:}'" || fail "obligation ${o%%:*}: theorem ${o##*:} not found by the audit"
  echo "   proved: ${o%%:*} (Coins.${o##*:})"
done
for P in "${OPEN[@]}"; do echo "   OPEN:   $P"; done
if [ "$HAVE_FINAL" = 1 ]; then
  echo "   Coins.coins_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n) is PROVED"
else
  echo "   Coins.coins_solutions is not there yet: only the conditional Coins.coins_of_obligations"
fi
if [ "$FULL" = 1 ]; then echo "   power_products_coins : PowerProductConjecture is PROVED (unconditional)"; fi
if [ "$CLOSED" = 1 ] && { [ "${#OPEN[@]}" -gt 0 ] || [ "$HAVE_FINAL" = 0 ]; }; then
  fail "--closed: ${#OPEN[@]} open obligation(s) or no coins_solutions"
fi
if [ "${#OPEN[@]}" -gt 0 ]; then
  echo "COINS CHECKS PASSED — ${#OPEN[@]} OBLIGATION(S) OPEN: ${OPEN[*]} (nothing is proved about the conjecture yet)"
elif [ "$HAVE_FINAL" = 0 ]; then
  echo "COINS CHECKS PASSED — all obligations proved, coins_solutions not assembled yet"
elif [ "$FULL" = 1 ]; then
  echo "ALL COINS CHECKS PASSED (--full)"
else
  echo "ALL COINS CHECKS PASSED (Coins only; run with --full for PowerProductsCoins)"
fi
