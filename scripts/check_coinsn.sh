#!/usr/bin/env bash
# Audit of "coins, crumbs, change" BALANCED BY RULE (K's rule: fixed sides, notes and change):
# `CoinsN/` on top of `Coins/` (layout, counts, room, cover), `FC/` and `LN/`. Sibling of
# scripts/check_coins.sh (which it leaves untouched). Fails unless:
#   (a) the immutable spec matches SHA256SUMS, the existing proof (PowerProducts.lean,
#       PowerProducts/, Certs/, PowerProductsFinal.lean) is identical to origin/master, the frame
#       LN/ is identical to origin/exp/slide-lean, and the audited Coins proof (Coins/, the FC
#       files it uses, PowerProductsCoins.lean, scripts/check_coins.sh) is identical to the
#       audited commit $AUDITED;
#   (b) the modules of CoinsN/ build (and, with --full, the library PowerProductsCoinsNotes,
#       which needs the certificate library for 3 <= n <= 4095);
#   (c) no sorry / admit / native_decide / axiom declarations / implemented_by / @[extern] /
#       unsafe / partial def in CoinsN/**, Coins/**, the FC files used and
#       PowerProductsCoinsNotes.lean (comments, docstrings, string literals stripped first);
#   (d) CoinsN/ imports only CoinsN/, Coins/, FC/{Frame,Crumbs,Shed,Greedy}, LN/ (no Slide/, no
#       Free6/); `#print axioms` of the main theorems and of every theorem of CoinsN/ shows only
#       propext, Classical.choice, Quot.sound;
#   (e) `CoinsN.rule_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)` exists with this type
#       (with --full also `power_products_coins_notes : PowerProductConjecture`);
#   (f) BY RULE: the dependencies of `CoinsN.rule_solutions` (types and proofs, followed through
#       this repository's modules) contain no module `*.Greedy` and no constant of the greedy
#       scale (`greedy*`, `solution_of_crumbs*`, `solution_of_inventory_offset`,
#       `solution_of_inventory_unsorted`, `BalanceSpec`).
# Usage: scripts/check_coinsn.sh [--full]
# Never run `lake update` / `lake clean`; if Lake starts compiling Mathlib, stop.
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f "$HOME/.elan/env" ] && source "$HOME/.elan/env"
export PATH="$HOME/.elan/bin:$PATH"

AUDITED=9facc66
MAIN_THEOREMS=(
  PowerProducts.CoinsN.notes_and_change
  PowerProducts.CoinsN.solution_of_orders
  PowerProducts.CoinsN.solution_of_rule
  PowerProducts.CoinsN.cover_n
  PowerProducts.CoinsN.fits
  PowerProducts.CoinsN.rule_solutions
  PowerProducts.Coins.count_obl
  PowerProducts.Coins.position_obl
  PowerProducts.Coins.capacity_obl
  PowerProducts.Coins.cover_obl
)
FC_USED=(FC/Frame.lean FC/Crumbs.lean FC/Shed.lean FC/Greedy.lean)
FULL_THEOREMS=(PowerProducts.power_products_coins_notes)

FULL=0
for a in "$@"; do
  case "$a" in --full) FULL=1;; *) echo "unknown option $a" >&2; exit 2;; esac
done
fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== (a) spec checksum, untouched existing proof, untouched frame, untouched audited Coins"
grep ' PowerProducts.lean$' SHA256SUMS | sha256sum -c - || fail "PowerProducts.lean differs from SHA256SUMS"
git fetch -q origin master exp/slide-lean 2>/dev/null || echo "   (warning: could not fetch origin; using local refs)"
git diff --quiet origin/master -- PowerProducts.lean PowerProducts Certs PowerProductsFinal.lean \
  || fail "the existing proof differs from origin/master"
git diff --quiet origin/exp/slide-lean -- LN || fail "the frame LN/ differs from origin/exp/slide-lean"
git cat-file -e "$AUDITED^{commit}" 2>/dev/null || fail "the audited commit $AUDITED is not in this repository"
git diff --quiet "$AUDITED" -- Coins "${FC_USED[@]}" PowerProductsCoins.lean scripts/check_coins.sh \
  || fail "the audited Coins proof differs from $AUDITED"
if [ -n "$(git status --porcelain -- PowerProducts.lean PowerProducts Certs PowerProductsFinal.lean LN FC Coins CoinsN PowerProductsCoins.lean PowerProductsCoinsNotes.lean)" ]; then
  fail "uncommitted changes (existing proof, LN, FC, Coins or CoinsN)"
fi
echo "   ok: existing proof identical to origin/master ($(git rev-parse --short origin/master)); LN/ identical to origin/exp/slide-lean ($(git rev-parse --short origin/exp/slide-lean)); Coins proof identical to $AUDITED"

mapfile -t BD < <(git ls-files 'CoinsN/*.lean' | sort)
[ "${#BD[@]}" -gt 0 ] || fail "no CoinsN files"
mapfile -t CO < <(git ls-files 'Coins/*.lean' | sort)
MODS=(); for f in "${BD[@]}"; do m="${f%.lean}"; MODS+=("${m//\//.}"); done

echo "== (b) build"
BLOG="$(nice -n 10 lake build "${MODS[@]}" 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build (CoinsN modules)"; }
echo "   ok: ${#MODS[@]} modules of CoinsN/"
if [ "$FULL" = 1 ]; then
  BLOG="$(nice -n 10 lake build PowerProductsCoinsNotes 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build PowerProductsCoinsNotes"; }
  echo "   ok: PowerProductsCoinsNotes"
fi

echo "== (c) placeholder scan"
SCAN=("${FC_USED[@]}" "${CO[@]}" "${BD[@]}")
[ -f PowerProductsCoinsNotes.lean ] && SCAN+=(PowerProductsCoinsNotes.lean)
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
BADIMP="$(grep -HnE '^import ' "${BD[@]}" | grep -vE 'import (CoinsN\.[A-Za-z]+|Coins\.[A-Za-z]+|FC\.(Frame|Crumbs|Shed|Greedy)|LN\.[A-Za-z0-9]+)$' || true)"
[ -z "$BADIMP" ] || { echo "$BADIMP"; fail "CoinsN/ imports something outside CoinsN/, Coins/, FC generic, LN/"; }
echo "   ok: imports stay inside CoinsN/, Coins/, FC/{Frame,Crumbs,Shed,Greedy}, LN/ (no Slide/, no Free6/)"

AUDIT="$(mktemp --suffix=.lean)"; trap 'rm -f "$AUDIT"' EXIT
{
  for m in "${MODS[@]}"; do echo "import $m"; done
  [ "$FULL" = 1 ] && echo "import PowerProductsCoinsNotes"
  cat <<'LEAN'
open Lean Elab Command in
/-- `#uses c`: the modules of this repository that `c` depends on (through types and proofs), and
the constants of the greedy scale among its dependencies -/
elab "#uses " id:ident : command => do
  let env ← getEnv
  let c0 ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let own (m : Name) : Bool := m.getRoot ∈ [`LN, `FC, `Coins, `CoinsN, `PowerProducts]
  let has (c : Name) (s : String) : Bool := (c.toString.splitOn s).length > 1
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[c0]
  let mut mods : NameSet := {}
  let mut greedy : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless own m do continue
    mods := mods.insert m
    if has c "greedy" || has c "solution_of_crumbs" || has c "solution_of_inventory_offset"
        || has c "solution_of_inventory_unsorted" || has c "BalanceSpec" then
      greedy := greedy.push c
    let some ci := env.find? c | continue
    for d in ci.getUsedConstantsAsSet do stack := stack.push d
  let ms := (mods.toList.map toString).toArray.qsort (· < ·)
  logInfo m!"USES-MODULES {" ".intercalate ms.toList}"
  logInfo m!"USES-GREEDY {greedy.size}"
LEAN
  echo "example : ∀ n, 4096 ≤ n → Nonempty (PowerProducts.Solution n) := PowerProducts.CoinsN.rule_solutions"
  echo "#uses PowerProducts.CoinsN.rule_solutions"
  for t in "${MAIN_THEOREMS[@]}"; do echo "#print axioms $t"; done
  if [ "$FULL" = 1 ]; then
    echo "example : PowerProducts.PowerProductConjecture := PowerProducts.power_products_coins_notes"
    for t in "${FULL_THEOREMS[@]}"; do echo "#print axioms $t"; done
  fi
  for f in "${BD[@]}"; do
    awk '/^namespace /{st[++d]=$2} /^(noncomputable )?section/{st[++d]=""} /^end( |$)/{if(d>0)d--}
         /^theorem /{p=""; for(i=1;i<=d;i++) if(st[i]!="") p=p st[i] "."; print "#print axioms " p $2}' "$f"
  done
} | awk '/^#print axioms/{ if (seen[$0]++) next } {print}' > "$AUDIT"
OUT="$(lake env lean "$AUDIT" 2>&1)" || { echo "$OUT" | tail -30; fail "axiom audit file does not compile"; }
SHOW=("${MAIN_THEOREMS[@]}"); [ "$FULL" = 1 ] && SHOW+=("${FULL_THEOREMS[@]}")
for t in "${SHOW[@]}"; do echo "$OUT" | grep -F "'$t'" || fail "main theorem $t missing"; done
NTH="$(echo "$OUT" | grep -c "depends on axioms\|does not depend on any axioms" || true)"
BAD="$(echo "$OUT" | grep -v 'USES-' | tr '\n' ' ' | grep -oE '\[[^]]*\]' | tr -d '[],' | tr ' ' '\n' \
       | grep -vE '^(propext|Classical\.choice|Quot\.sound)?$' || true)"
[ -z "$BAD" ] || { echo "$OUT" | grep -E "$(echo $BAD | tr ' ' '|')"; fail "non-standard axioms: $BAD"; }
echo "   ok: $NTH theorems, axioms within {propext, Classical.choice, Quot.sound}"

echo "== (e) the theorem"
echo "   CoinsN.rule_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n) is PROVED"
if [ "$FULL" = 1 ]; then echo "   power_products_coins_notes : PowerProductConjecture is PROVED (unconditional)"; fi

echo "== (f) by rule: no greedy scale among the dependencies of CoinsN.rule_solutions"
USES="$(echo "$OUT" | tr '\n' ' ' | grep -oE 'USES-MODULES [A-Za-z0-9. ]*' | head -1 | sed 's/ *\(USES-GREEDY.*\)\?$//')"
[ -n "$USES" ] || fail "the dependency report is missing"
echo "$OUT" | grep -q 'USES-GREEDY 0$' || { echo "$OUT" | grep 'USES-'; fail "rule_solutions depends on the greedy scale"; }
case " $USES " in *Greedy*) echo "$USES"; fail "rule_solutions depends on a module *.Greedy";; esac
echo "   ok: ${USES#USES-MODULES } — no *.Greedy, no greedy constant"

if [ "$FULL" = 1 ]; then
  echo "ALL COINSN CHECKS PASSED (--full)"
else
  echo "ALL COINSN CHECKS PASSED (CoinsN only; run with --full for PowerProductsCoinsNotes)"
fi
