#!/usr/bin/env bash
# Check all LN files in dependency order (module names LN.<File>), from the worktree root.
# Needs .lake/packages and .lake/build set up as in research/beautiful/RULES.md ("Machine").
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH
mkdir -p .lake/build/lib/lean/LN
for f in TileFrame Columns Balance Assemble Inventory Example64Balanced Counting Closure Greedy; do
  lake env lean research/beautiful/ln/$f.lean -o .lake/build/lib/lean/LN/$f.olean
done
for f in Example32 Example32Columns Example64Inventory; do
  lake env lean research/beautiful/ln/$f.lean
done
AX=$(mktemp --suffix=.lean)
printf 'import LN.Counting\nimport LN.Closure\nimport LN.Greedy\nopen PowerProducts.TileFrame\n#print axioms solution_of_tiling\n#print axioms solution_of_columns\n#print axioms solution_of_columns_choice\n#print axioms solution_of_columns_balanced\n#print axioms balance_blocks\n#print axioms columns_perm\n#print axioms packing\n#print axioms solution_of_inventory\n#print axioms card_height\n#print axioms card_bases_mod4\n#print axioms classCount_eq_sum\n#print axioms card_height_approx\n#print axioms closure_runs\n#print axioms closure_pairs\n#print axioms typeLaw\n#print axioms orun_window\n#print axioms greedy_of_sorted\n#print axioms solution_of_inventory_unsorted\n' > "$AX"
lake env lean "$AX"
! grep -nE "sorry|admit|native_decide|^axiom|implemented_by|@\[extern" research/beautiful/ln/*.lean
echo "LN: all files OK"
