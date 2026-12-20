# K6 LOG — Agent K ("coin grid"), strategic adjustment 6

Branch `exp/adj6-k-coins`. Status words: LEAN / CAND / TESTED.

## 2026-12-20

* 04:40 UTC. Read MISSION_ADJUSTMENT_6, ADJ6_BRIEF, orch/COIN_GRID, N's ONE_PAGE / PATH_FREE_SIXES /
  TALLY_METHOD §6–8, frame statements (TileFrame, Columns, Inventory, Balance, Families).
* 05:10 UTC. **LEAN** `k6/lean/Foursome.lean` (checked alone in the built audit tree, output in
  `k6/lean/Foursome.check.txt`; axioms ⊆ {propext, Classical.choice, Quot.sound}; no sorry):
  `foursome` (a zero-sum block moved along slopes of signed sum 0 stays a tile; members 0..3 cancel
  with + − − +), `pair_const`, `tri_four`, `tri_pair`, `five_four`, `six_pair`, `six_four`,
  `mid_pair`, `coin0_D`, `trim_valid`.
