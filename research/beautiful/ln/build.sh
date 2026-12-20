#!/usr/bin/env bash
# Check all LN files in dependency order (module names LN.<File>), from the worktree root.
# Needs .lake/packages and .lake/build set up as in research/beautiful/RULES.md ("Machine").
# Run from the worktree root.
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH
# (2026-12-20, LA) The Lean files now live in the top-level Lake library `LN/` (modules LN.*).
nice -n 5 lake build LN Slide.Balance
AX=$(mktemp --suffix=.lean)
printf 'import LN.Counting\nimport LN.Closure\nimport LN.Greedy\nimport LN.Board\nimport LN.LayoutBlocks\nimport LN.ClosureExplicit\nimport Slide.Balance\nopen PowerProducts.TileFrame\n#print axioms solution_of_tiling\n#print axioms solution_of_columns\n#print axioms solution_of_columns_choice\n#print axioms solution_of_columns_balanced\n#print axioms balance_blocks\n#print axioms columns_perm\n#print axioms packing\n#print axioms solution_of_inventory\n#print axioms card_height\n#print axioms card_bases_mod4\n#print axioms classCount_eq_sum\n#print axioms card_height_approx\n#print axioms closure_runs\n#print axioms closure_pairs\n#print axioms typeLaw\n#print axioms orun_window\n#print axioms greedy_of_sorted\n#print axioms solution_of_inventory_unsorted\n#print axioms frameExps_perm_chains\n#print axioms aTriples_exps\n#print axioms aFives_exps\n#print axioms cTriples_exps\n#print axioms sixes1_exps\n#print axioms sixes3_exps\n#print axioms hcount_of_class\n#print axioms length_uncoveredU_single\n#print axioms height_ge_three\n#print axioms triple_parity_switch\n#print axioms fiveBlock_absD\n#print axioms windowQuadA_absD\n#print axioms oneTriple_absD\n#print axioms sixes1LA_exps\n#print axioms sixes3LA_exps\n#print axioms aPairs_eq_map\n#print axioms fiveLA_absD\n#print axioms closure_explicit\n#print axioms PowerProducts.Slide.Params.solution_of_slide\n#print axioms PowerProducts.Slide.Params.balance_slide\n#print axioms PowerProducts.Slide.Params.closure_slide\n#print axioms PowerProducts.Slide.Params.kappa_eq\n#print axioms PowerProducts.Slide.bank_of_numeric\n' > "$AX"
lake env lean "$AX"
! grep -nE "sorry|admit|native_decide|^axiom|implemented_by|@\[extern" LN/*.lean Slide/Balance.lean
echo "LN: all files OK"
