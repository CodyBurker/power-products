#!/usr/bin/env bash
# Audit of the proof of the Power Products conjecture via the slide design
# (`LN/`, `Slide/`, `PowerProductsSlide.lean`); modelled on scripts/check_binary.sh. Fails unless:
#   (a) the immutable spec matches SHA256SUMS and the existing proof (PowerProducts.lean,
#       PowerProducts/, Certs/, PowerProductsFinal.lean) is identical to origin/master;
#   (b) the modules of LN/ and Slide/ build (and, with --full, the library PowerProductsSlide,
#       which needs the certificate library for 3 <= n <= 4099);
#   (c) no sorry / admit / native_decide / axiom declarations / implemented_by / @[extern] /
#       unsafe / partial def in LN/**, Slide/** and PowerProductsSlide.lean (comments, docstrings
#       and string literals are stripped before the scan);
#   (d) `#print axioms` of the main theorems (list below) and of every theorem of LN/** and
#       Slide/** shows only propext, Classical.choice, Quot.sound.
# It then reports (e) which obligations of Slide/Spec.lean are proved (theorem names
# `count_obl`, `pack_obl`, `board_obl`, `position_obl`, `parity_obl`, `cover_obl`, `bank_obl`)
# and whether the unconditional theorem `power_products_slide` exists. A missing obligation is
# NOT a failure of this script: the script certifies that what exists is sound, and says what
# is open.
# Usage: scripts/check_slide.sh [--full]      (from anywhere inside the repository)
#        SLIDE_SKIP="Slide/X.lean …" scripts/check_slide.sh   leaves out work-in-progress files
#        (they are reported as SKIPPED; a run with SLIDE_SKIP is not a full audit).
# The audited files are the ones tracked by git (untracked work in progress is reported but not
# built). Never run `lake update` / `lake clean`; if Lake starts compiling Mathlib, stop.
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f "$HOME/.elan/env" ] && source "$HOME/.elan/env"
export PATH="$HOME/.elan/bin:$PATH"

# ---- main theorems (edit when new top-level theorems exist) ----------------------------------
MAIN_THEOREMS=(
  PowerProducts.TileFrame.solution_of_inventory_unsorted
  PowerProducts.Slide.Params.solution_of_slide
  PowerProducts.Slide.solution_of_specs
  PowerProducts.Slide.slide_theorem
  PowerProducts.Slide.slide_of_obligations
  PowerProducts.Slide.count_obl
  PowerProducts.Slide.pack_obl
  PowerProducts.Slide.board_obl
  PowerProducts.Slide.position_obl
  PowerProducts.Slide.parity_obl
  PowerProducts.Slide.cover_obl
  PowerProducts.Slide.bank_obl
)
# the proofs of the obligations of Slide/Spec.lean (reported in (e))
OBLIGATIONS=(count_obl pack_obl board_obl position_obl parity_obl cover_obl bank_obl)
# checked only with --full (they live in PowerProductsSlide.lean, which imports the certificates)
FULL_THEOREMS=(
  PowerProducts.power_products_of_slide_specs
  PowerProducts.power_products_of_slide_obligations
  PowerProducts.power_products_slide
)
# -----------------------------------------------------------------------------------------------

FULL=0
[ "${1:-}" = "--full" ] && FULL=1

fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== (a) spec checksum and untouched existing proof"
grep ' PowerProducts.lean$' SHA256SUMS | sha256sum -c - || fail "PowerProducts.lean differs from SHA256SUMS"
git fetch -q origin master 2>/dev/null || echo "   (warning: could not fetch origin/master; using local ref)"
git diff --quiet origin/master -- PowerProducts.lean PowerProducts Certs PowerProductsFinal.lean \
  || fail "the existing proof differs from origin/master (PowerProducts.lean, PowerProducts/, Certs/, PowerProductsFinal.lean)"
if [ -n "$(git status --porcelain -- PowerProducts.lean PowerProducts Certs PowerProductsFinal.lean)" ]; then
  fail "uncommitted changes to the existing proof"
fi
echo "   ok: identical to origin/master ($(git rev-parse --short origin/master))"

mapfile -t BD < <(git ls-files 'LN/*.lean' 'Slide/*.lean' | sort)
# SLIDE_SKIP="Slide/A.lean Slide/B.lean": work-in-progress files to leave out (reported, NOT audited)
if [ -n "${SLIDE_SKIP:-}" ]; then
  KEEP=()
  for f in "${BD[@]}"; do
    case " $SLIDE_SKIP " in *" $f "*) echo "   SKIPPED (not built, not audited): $f";; *) KEEP+=("$f");; esac
  done
  BD=("${KEEP[@]}")
fi
[ "${#BD[@]}" -gt 0 ] || fail "no LN/Slide files"
UNTRACKED="$(git ls-files --others --exclude-standard 'LN/*.lean' 'Slide/*.lean' || true)"
[ -z "$UNTRACKED" ] || echo "   note: untracked (not audited): $(echo $UNTRACKED)"
MODS=(); for f in "${BD[@]}"; do m="${f%.lean}"; MODS+=("${m//\//.}"); done

echo "== (b) build"
BLOG="$(nice -n 5 lake build "${MODS[@]}" 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build (LN, Slide modules)"; }
echo "   ok: ${#MODS[@]} modules of LN/ and Slide/"
if [ "$FULL" = 1 ]; then
  BLOG="$(nice -n 5 lake build PowerProductsSlide 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build PowerProductsSlide"; }
  echo "   ok: PowerProductsSlide"
fi

echo "== (c) placeholder scan"
SCAN=("${BD[@]}")
[ -f PowerProductsSlide.lean ] && SCAN+=(PowerProductsSlide.lean)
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

echo "== (d) axiom audit"
AUDIT="$(mktemp --suffix=.lean)"; trap 'rm -f "$AUDIT"' EXIT
{
  for m in "${MODS[@]}"; do echo "import $m"; done
  [ "$FULL" = 1 ] && echo "import PowerProductsSlide"
  for t in "${MAIN_THEOREMS[@]}"; do echo "#print axioms $t"; done
  if [ "$FULL" = 1 ]; then for t in "${FULL_THEOREMS[@]}"; do echo "#print axioms $t"; done; fi
  # every theorem of the LN and Slide libraries (namespace stack + name, as in scripts/check.sh)
  for f in "${BD[@]}"; do
    awk '/^namespace /{st[++d]=$2} /^(noncomputable )?section/{st[++d]=""} /^end( |$)/{if(d>0)d--}
         /^theorem /{p=""; for(i=1;i<=d;i++) if(st[i]!="") p=p st[i] "."; print "#print axioms " p $2}' "$f"
  done
} | awk '!seen[$0]++' > "$AUDIT"
# a main theorem that does not exist yet is skipped with a note (it is listed in advance)
OUT="$(lake env lean "$AUDIT" 2>&1)" || {
  MISSING="$(echo "$OUT" | grep -ioE "unknown (constant|identifier) [\`'][^\`']*[\`']" \
             | grep -oE "[\`'][^\`']*[\`']" | tr -d "\`'" || true)"
  if [ -n "$MISSING" ] && ! echo "$OUT" | grep -iv "unknown constant\|unknown identifier" | grep -q "error"; then
    echo "   note: not yet defined, skipped: $(echo $MISSING)"
    for t in $MISSING; do
      case " ${MAIN_THEOREMS[*]} ${FULL_THEOREMS[*]} " in
        *" $t "*) ;;
        *) echo "$OUT"; fail "unknown constant $t (not a listed main theorem)";;
      esac
      grep -vxF "#print axioms $t" "$AUDIT" > "$AUDIT.tmp" || true; mv "$AUDIT.tmp" "$AUDIT"
    done
    OUT="$(lake env lean "$AUDIT" 2>&1)" || { echo "$OUT"; fail "axiom audit file does not compile"; }
  else
    echo "$OUT"; fail "axiom audit file does not compile"
  fi
}
SHOW=("${MAIN_THEOREMS[@]}"); [ "$FULL" = 1 ] && SHOW+=("${FULL_THEOREMS[@]}")
for t in "${SHOW[@]}"; do echo "$OUT" | grep -F "'$t'" || true; done
NTH="$(echo "$OUT" | grep -c "depends on axioms\|does not depend on any axioms" || true)"
BAD="$(echo "$OUT" | tr '\n' ' ' | grep -oE '\[[^]]*\]' | tr -d '[],' | tr ' ' '\n' \
       | grep -vE '^(propext|Classical\.choice|Quot\.sound)?$' || true)"
[ -z "$BAD" ] || { echo "$OUT" | grep -E "$(echo $BAD | tr ' ' '|')"; fail "non-standard axioms: $BAD"; }
echo "   ok: $NTH theorems, axioms within {propext, Classical.choice, Quot.sound}"

echo "== (e) obligations of Slide/Spec.lean"
OPEN=0
for o in "${OBLIGATIONS[@]}"; do
  if echo "$OUT" | grep -qF "'PowerProducts.Slide.$o'"; then echo "   proved: $o"; else echo "   OPEN:   $o"; OPEN=$((OPEN+1)); fi
done
if [ "$FULL" = 1 ]; then
  if echo "$OUT" | grep -qF "'PowerProducts.power_products_slide'"; then
    echo "   power_products_slide : PowerProductConjecture is PROVED (unconditional)"
  else
    echo "   power_products_slide does not exist yet: the result is CONDITIONAL on the $OPEN open obligations"
  fi
fi
if [ "$FULL" = 1 ]; then echo "ALL SLIDE CHECKS PASSED (--full); open obligations: $OPEN"; else echo "ALL SLIDE CHECKS PASSED (LN + Slide only; run with --full for PowerProductsSlide); open obligations: $OPEN"; fi
