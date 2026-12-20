# Agent LN (Lean frame) — log

## 2026-12-20
- Branch `exp/beauty-ln` from master 6becda0.
- `TileFrame.lean` (LEAN, self-contained: imports only `PowerProducts.Basic` + Mathlib.Tactic):
  `Tile`, `Piece` (copy of Compose's `Item2`), `Tiling n`, `Tiling.toSolution`,
  `solution_of_tiling`. Compiles with `lake env lean` (~5 s). Design: one `perm` hypothesis over
  cells ++ exponents of tiles and pieces; special classes are `Piece`s (`loose`, `square`).
- Sanity instance found by `search` (s2.py, scratch): N = 32, z = 18 on cell 1; column 1 levels
  1..5 five {9,19,21 ‖ 22,27}, column 3 quad (29−,23+,25−,31+), column 5 (11+,26−,15+),
  column 7 (13−,17−,30+); D = −113 + 66 + 4 + 43 = 0.
- `Example32.lean` (LEAN): `tiling32 : Tiling 16`, all four hypotheses by `decide`, ~2 s.
- `Columns.lean` (LEAN): linear base predicate, `mem_frameExps` (exponents = chains O and V),
  `columns_perm` (bases = disjoint union of the columns), `stack`/`stack_cells`/`stack_D`,
  `column_split`, and `solution_of_columns` (column form of the frame theorem: start levels +
  blocks per column + pieces; one permutation hypothesis on the uncovered cells and exponents).
  Build order: `lake env lean research/beautiful/ln/TileFrame.lean -o .lake/build/lib/lean/LN/TileFrame.olean`,
  then the same for Columns (module names `LN.TileFrame`, `LN.Columns`).
- `Example32Columns.lean` (LEAN): same instance through `solution_of_columns`, all by `decide`.
- `Balance.lean` (LEAN): `flipB` (negates D, keeps exponents and zero sum), `apOrders x` (8 orders
  of the AP quad, D ∈ {0, ±6, ±8, ±10}), Agent G's `bank`/`greedy` copied with attribution,
  `orient`, `balance_blocks` (greedy + bank ⇒ flips and quad orders with Σ D = 0), `packing`
  (L ≥ 3 ⇒ head 0/5/6/3 + quads), `blocksLen_head_quads`.
- `Assemble.lean` (LEAN): `Rel` (re-ordering/re-signing of a tile), `solution_of_columns_choice`
  (layers T/C on canonical blocks, balance on chosen versions in any order; distinctness of the
  blocks is derived from the exponent permutation), `solution_of_columns_balanced` (balance layer
  discharged by `balance_blocks`: fixed tiles F in greedy order, K ≥ 2 AP quads, Σ D(F) even).
- Round 2 (coordinator task: `solution_of_inventory`). `Inventory.lean` (LEAN): `headOf`, `assign`
  (heads by `use k mod 4`, then quads), `assign_spec` (every column filled exactly; the assigned
  blocks are a permutation of the inventory), `sum_use`, `card_frameBases`, and
  `solution_of_inventory`. The quad count is derived from `hcount` (a board count independent of
  the tiles) + the length of `hnum`. `Example64Inventory.lean` (LEAN): n = 32 from the inventory.
- `Counting.lean` (LEAN): `card_frameExps`, `card_bases_mod4` (#bases(2n) = n, n−1, n+1, n by n mod 4;
  TILING3 §1's "#bases − #exponents" should read "#bases − n"), `height_eq_iff`, `card_height`
  (columns of height L+1 = odd integers in (N/2^(L+1), N/2^L]), `card_height_approx` (= N/2^(L+2)
  or +1), `classCount_eq_sum`. Lemma C3 itself not done (summation against the geometric series).
- Round 3 (owner adjustment 3 §7). `Closure.lean` (LEAN): `pairBlock`, `apBlock` (= IsAPQuad),
  `pairUp_spec` (CL Lemma 1, constructive), runs (`run_split`, `run_dominoes`, `orun_perm`: an
  O-run is AP quads + ≤ 1 domino), `closure_pairs` (Theorem 3 (a) abstract, with re-cuts),
  `closure_runs` (Theorem 3 (a) for runs + hole pairs), `windowQuad`/`windowQuad'`, `typeLaw`,
  `quad_odd_even`.
- `orun_window(')` (window run surgery), `DEPENDENCY_MAP.md`, `Greedy.lean` (LEAN:
  `greedy_of_sorted`, `solution_of_inventory_unsorted`). Not done: CL Theorem 5, Lemma C3.

## 2026-12-20 — round 4 (Lean-first)
- Worktree isolation prevented using the shared worktree `.claude/worktrees/slide-lean`; worked in my own
  worktree on a local branch tracking `origin/exp/slide-lean`, copied the shared `.lake/build` oleans,
  committed only new `LN/*.lean` files and pushed to `exp/slide-lean` (rebasing on LA/LC commits).
- LN/Chains.lean (frameExps_perm_chains), LN/Families.lean (families as runs), LN/Board.lean (heights,
  uncovered cells, hcount per class), LN/DBounds.lean (parity switch, |D| ≤ 3N), LN/LayoutBlocks.lean
  (bridges to LA's block orders). All LEAN; `lake build LN` passes; axioms standard.
- Found: V-chain empty at N = 4 (vChain_top needs N ≥ 6); round-3 windowQuad has |D| ≈ 4N.

## 2026-12-20 — round 5
- Slide/Balance.lean: the whole balance layer for LA's inventory (any Params), `solution_of_slide`.
- LN/ClosureExplicit.lean + `closure_slide`: the closure part of hnum with LA's explicit witnesses.
- Incident: commit 7a87430 imported Slide.Spec while LA's Spec had started importing Slide.Balance
  (import cycle on the branch for a few minutes); fixed in 1a03284 (no Spec import; `bank_of_numeric`
  states BankSpec's three facts directly).

## 2026-12-20 — round 6
- Slide/Pack.lean (pack_obl), Slide/Board.lean (board_obl), Slide/Parity.lean (parity_obl).
- 4a379d5 broken (hFm; quads_par omega OOM, 11–13 GB); lesson: omega uses ALL hypotheses in context —
  keep big disjunctions out (separate lemmas with minimal hypotheses), case-split n mod 16 with norm_num first.
- Repaired 2b500ba; scripts/check_slide.sh (SLIDE_SKIP=Slide/Position.lean) passed: count/pack/board/parity proved.

## 2026-12-20 — round 7
- Slide/CoverCells.lean: uncovered_perm, pieces_cells/exps, cover_of_exps (CoverSpec ⇐ exponent-only perm). LEAN.
- Slide/CoverV.lean: vchain_eq / vchain_params (V chain as an ordered list of layout runs). LEAN.
- Slide/CoverO.lean: ochain_eq / ochain_params (O chain, 15 runs in order). LEAN.
- Stopped before the R1/R3/W surgery: LA's Slide/CoverRuns.lean (c15eaa6) has hole_even/odd, window0/1.
