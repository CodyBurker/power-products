#!/usr/bin/env bash
# Audit of the proof of the Power Products conjecture via the free-sixes variant of the slide
# design (`Free6/`, `PowerProductsFree6.lean`); modelled on scripts/check_slide.sh. Fails unless:
#   (a) the immutable spec matches SHA256SUMS, the existing proof (PowerProducts.lean,
#       PowerProducts/, Certs/, PowerProductsFinal.lean) is identical to origin/master, and the
#       slide design (LN/, Slide/, PowerProductsSlide.lean, scripts/check_slide.sh) is identical
#       to origin/exp/slide-lean;
#   (b) the modules of Free6/ build (and, with --full, the library PowerProductsFree6, which
#       needs the certificate library for 3 <= n <= 4099);
#   (c) no sorry / admit / native_decide / axiom declarations / implemented_by / @[extern] /
#       unsafe / partial def in Free6/** (except the test harness Free6/Test.lean, which is not
#       imported by any proof) and PowerProductsFree6.lean;
#   (d) `#print axioms` of the main theorems and of every theorem of Free6/** shows only
#       propext, Classical.choice, Quot.sound;
#   (e) the seven obligations are proved (`Slide.count_obl`, `Slide.pack_obl`, `Slide.board_obl`,
#       `Free6.position_obl6`, `Free6.parity_obl6`, `Free6.cover_obl6`, `Free6.bank_obl6`) and
#       `Free6.free6_solutions` exists;
#   (f) the proof of `free6_solutions` does not depend on the slide design's own obligations
#       about the six block (`position_obl`, `parity_obl`, `cover_obl`, `bank_obl`), on its
#       sixes, inventory or closure, nor on LC's position lemmas P4, P5. It then lists the
#       constants about the six block that still occur (in statements of reused lemma bundles
#       and in `Params.z`).
# The slide design itself (LN/, Slide/) is audited by scripts/check_slide.sh, not here.
# Usage: scripts/check_free6.sh [--full]      (from anywhere inside the repository)
# Never run `lake update` / `lake clean`; if Lake starts compiling Mathlib, stop.
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f "$HOME/.elan/env" ] && source "$HOME/.elan/env"
export PATH="$HOME/.elan/bin:$PATH"

MAIN_THEOREMS=(
  PowerProducts.TileFrame.solution_of_inventory_unsorted
  PowerProducts.Free6.solution_of_free6
  PowerProducts.Free6.solution_of_specs6
  PowerProducts.Free6.free6_theorem
  PowerProducts.Free6.free6_of_obligations
  PowerProducts.Slide.count_obl
  PowerProducts.Slide.pack_obl
  PowerProducts.Slide.board_obl
  PowerProducts.Free6.position_obl6
  PowerProducts.Free6.parity_obl6
  PowerProducts.Free6.cover_obl6
  PowerProducts.Free6.bank_obl6
  PowerProducts.Free6.free6_solutions
)
OBLIGATIONS=(Slide.count_obl Slide.pack_obl Slide.board_obl Free6.position_obl6 Free6.parity_obl6
  Free6.cover_obl6 Free6.bank_obl6)
FULL_THEOREMS=(
  PowerProducts.power_products_of_free6_specs
  PowerProducts.power_products_free6
)
# constants of the slide design that the free-sixes proof must NOT use
FORBIDDEN='^PowerProducts\.Slide\.(position_obl|parity_obl|cover_obl|bank_obl|cover_spec|parity_spec|slide_theorem|slide_of_obligations|solution_of_specs|Position|Parity|PositionSpec|ParitySpec|CoverSpec|BankSpec|Params\.(sixes|T3|T5|T6|Q|Qa|Qrest|Fl|core|switch|Os|Vs|apA|left2|pairs4|recuts|fivePairs|bank|win|oDom0|windowBlock|r3Pieces|wPieces|r2Len|r3Len|pos_P4|pos_P5|honest_runs|order_O|order_V|pairs_enough|bank_numeric|cover_core|free_exps|T6_exps.*|closure_slide|Lin|lin_of))$'
# constants about the six block that are tolerated (reported): they occur in the statements of
# LC's `lite`, `clean`, LN's `Facts` (field `ht6`), and in `Params.z` / LA's `extras_perm`
SIXISH='^PowerProducts\.Slide\.Params\.(t6|y0|r2Start|r3Start|wStart|wLen)$'

FULL=0
[ "${1:-}" = "--full" ] && FULL=1
fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== (a) spec checksum, untouched existing proof, untouched slide design"
grep ' PowerProducts.lean$' SHA256SUMS | sha256sum -c - || fail "PowerProducts.lean differs from SHA256SUMS"
git fetch -q origin master exp/slide-lean 2>/dev/null || echo "   (warning: could not fetch origin; using local refs)"
git diff --quiet origin/master -- PowerProducts.lean PowerProducts Certs PowerProductsFinal.lean \
  || fail "the existing proof differs from origin/master"
git diff --quiet origin/exp/slide-lean -- LN Slide PowerProductsSlide.lean scripts/check_slide.sh \
  || fail "the slide design (LN/, Slide/, PowerProductsSlide.lean, scripts/check_slide.sh) differs from origin/exp/slide-lean"
if [ -n "$(git status --porcelain -- PowerProducts.lean PowerProducts Certs PowerProductsFinal.lean LN Slide PowerProductsSlide.lean Free6 PowerProductsFree6.lean)" ]; then
  fail "uncommitted changes (existing proof, slide design or Free6)"
fi
echo "   ok: existing proof identical to origin/master ($(git rev-parse --short origin/master)); LN/, Slide/ identical to origin/exp/slide-lean ($(git rev-parse --short origin/exp/slide-lean))"

mapfile -t BD < <(git ls-files 'Free6/*.lean' | sort)
[ "${#BD[@]}" -gt 0 ] || fail "no Free6 files"
MODS=(); for f in "${BD[@]}"; do m="${f%.lean}"; MODS+=("${m//\//.}"); done

echo "== (b) build"
BLOG="$(nice -n 10 lake build "${MODS[@]}" 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build (Free6 modules)"; }
echo "   ok: ${#MODS[@]} modules of Free6/"
if [ "$FULL" = 1 ]; then
  BLOG="$(nice -n 10 lake build PowerProductsFree6 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build PowerProductsFree6"; }
  echo "   ok: PowerProductsFree6"
fi

echo "== (c) placeholder scan"
SCAN=(); for f in "${BD[@]}"; do [ "$f" = "Free6/Test.lean" ] || SCAN+=("$f"); done
[ -f PowerProductsFree6.lean ] && SCAN+=(PowerProductsFree6.lean)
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
echo "   ok: ${#SCAN[@]} files clean (Free6/Test.lean is a test harness, imported by no proof, not scanned)"
for f in "${SCAN[@]}"; do
  if grep -q '^import Free6.Test' "$f"; then fail "$f imports the test harness"; fi
done

echo "== (d) axiom audit"
AUDIT="$(mktemp --suffix=.lean)"; trap 'rm -f "$AUDIT"' EXIT
{
  for m in "${MODS[@]}"; do [ "$m" = "Free6.Test" ] || echo "import $m"; done
  [ "$FULL" = 1 ] && echo "import PowerProductsFree6"
  for t in "${MAIN_THEOREMS[@]}"; do echo "#print axioms $t"; done
  if [ "$FULL" = 1 ]; then for t in "${FULL_THEOREMS[@]}"; do echo "#print axioms $t"; done; fi
  for f in "${BD[@]}"; do
    [ "$f" = "Free6/Test.lean" ] && continue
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
for o in "${OBLIGATIONS[@]}"; do
  if echo "$OUT" | grep -qF "'PowerProducts.$o'"; then echo "   proved: $o"; else fail "obligation $o is not proved"; fi
done
echo "   free6_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n) is PROVED"
if [ "$FULL" = 1 ]; then
  echo "   power_products_free6 : PowerProductConjecture is PROVED (unconditional)"
fi

echo "== (f) dependencies on the slide design"
DEPS="$(lake env lean scripts/free6_deps.lean 2>&1)" || { echo "$DEPS" | tail -20; fail "dependency report does not compile"; }
DEPS="$(echo "$DEPS" | sed -n 's/^SLIDE_DEP //p')"
ND="$(echo "$DEPS" | grep -c . || true)"
[ "$ND" -gt 0 ] || fail "empty dependency report"
BADDEP="$(echo "$DEPS" | grep -E "$FORBIDDEN" || true)"
[ -z "$BADDEP" ] || { echo "$BADDEP"; fail "free6_solutions depends on six-block parts of the slide design"; }
echo "   ok: free6_solutions uses $ND constants of PowerProducts.Slide, none of them forbidden"
echo "   constants about the six block that still occur (in statements of reused lemma bundles and in Params.z):"
echo "$DEPS" | grep -E "$SIXISH" | sed 's/^/      /' || true
if [ "$FULL" = 1 ]; then echo "ALL FREE6 CHECKS PASSED (--full)"; else echo "ALL FREE6 CHECKS PASSED (Free6 only; run with --full for PowerProductsFree6)"; fi
