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
* 05:55 UTC. **TESTED** `k6/scripts/coins.py` (first version): coin-grid builder, no search, for the
  ten classes n mod 16 ∈ {0, 8; 3, 7, 11, 15; 1, 5, 9, 13} (pieces = loose + d "trims"
  (q²)^e = q^(2e) at the bottoms of both ladders; trades 4+4 → 3+5 and 6 → 3+3; triples and sixes in
  pairs, fives in fours). Sweep n = 16..6000, exact verifier of N: every covered n ≥ 842 is solved,
  last failure n = 841 (class 9); failures below are trades (too few tall columns), fives (room),
  trims (small columns). Classes n ≡ 2 (mod 4) and n ≡ 4, 12 (mod 16) are NOT covered by
  {loose, trims}: residue obstruction (see INITIAL.md).
