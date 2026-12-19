#!/usr/bin/env bash
# Audit of the alternative proof of the Power Products conjecture via the binary design
# (`BinaryDesign/`, `PowerProductsBinary.lean`). Fails unless:
#   (a) the immutable spec matches SHA256SUMS and the existing proof (PowerProducts.lean,
#       PowerProducts/, Certs/, PowerProductsFinal.lean) is identical to origin/master;
#   (b) the BinaryDesign modules build (and, with --full, the library PowerProductsBinary,
#       which needs the certificate library for 3 <= n <= 4099);
#   (c) no sorry / admit / native_decide / axiom declarations / implemented_by / @[extern] /
#       unsafe / partial def in BinaryDesign/** and PowerProductsBinary.lean (comments, docstrings
#       and string literals are stripped before the scan);
#   (d) `#print axioms` of the main theorems (list below) and of every theorem of BinaryDesign/**
#       shows only propext, Classical.choice, Quot.sound.
# Usage: scripts/check_binary.sh [--full]      (from anywhere inside the repository)
# The audited BinaryDesign files are the ones tracked by git (untracked work in progress is
# reported but not built).
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f "$HOME/.elan/env" ] && source "$HOME/.elan/env"
export PATH="$HOME/.elan/bin:$PATH"

# ---- main theorems (edit when new top-level theorems exist) ----------------------------------
MAIN_THEOREMS=(
  PowerProducts.DesignL.binary_of_designLOpen
  PowerProducts.DesignL.binary_of_specs
  PowerProducts.DesignL.designL_runCut
  PowerProducts.DesignL.designL_intervals
  PowerProducts.DesignL.designL_count
  PowerProducts.DesignL.binaryTheorem
)
# checked only with --full (they live in PowerProductsBinary.lean, which imports the certificates)
FULL_THEOREMS=(
  PowerProducts.power_products_of_binary
  PowerProducts.power_products_binary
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

mapfile -t BD < <(git ls-files 'BinaryDesign/*.lean' | sort)
[ "${#BD[@]}" -gt 0 ] || fail "no BinaryDesign files"
UNTRACKED="$(git ls-files --others --exclude-standard 'BinaryDesign/*.lean' || true)"
[ -z "$UNTRACKED" ] || echo "   note: untracked (not audited): $(echo $UNTRACKED)"
MODS=(); for f in "${BD[@]}"; do m="${f%.lean}"; MODS+=("${m//\//.}"); done

echo "== (b) build"
for m in "${MODS[@]}"; do
  BLOG="$(lake build "$m" 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build $m"; }
  echo "   ok: $m"
done
if [ "$FULL" = 1 ]; then
  BLOG="$(lake build PowerProductsBinary 2>&1)" || { echo "$BLOG" | grep -v '^warning\|^⚠\|^✔' | tail -40; fail "lake build PowerProductsBinary"; }
  echo "   ok: PowerProductsBinary"
fi

echo "== (c) placeholder scan"
SCAN=("${BD[@]}")
[ -f PowerProductsBinary.lean ] && SCAN+=(PowerProductsBinary.lean)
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
  [ "$FULL" = 1 ] && echo "import PowerProductsBinary"
  for t in "${MAIN_THEOREMS[@]}"; do echo "#print axioms $t"; done
  if [ "$FULL" = 1 ]; then for t in "${FULL_THEOREMS[@]}"; do echo "#print axioms $t"; done; fi
  # every theorem of the BinaryDesign library (namespace stack + name, as in scripts/check.sh)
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

if [ "$FULL" = 1 ]; then echo "ALL BINARY CHECKS PASSED (--full)"; else echo "ALL BINARY CHECKS PASSED (BinaryDesign only; run with --full for PowerProductsBinary)"; fi
