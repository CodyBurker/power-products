# K6 LOG — Agent K ("coin grid"), strategic adjustment 6

Branch `exp/adj6-k-coins`. Status words: LEAN / CAND / TESTED.

## 2026-12-20

* 04:40 UTC. Read MISSION_ADJUSTMENT_6, ADJ6_BRIEF, orch/COIN_GRID, N's ONE_PAGE / PATH_FREE_SIXES /
  TALLY_METHOD §6–8, frame statements (TileFrame, Columns, Inventory, Balance, Families).
* 05:02 UTC. **LEAN** `k6/lean/Foursome.lean` (checked alone in the built audit tree, output in
  `k6/lean/Foursome.check.txt`; axioms ⊆ {propext, Classical.choice, Quot.sound}; no sorry):
  `foursome` (a zero-sum block moved along slopes of signed sum 0 stays a tile; members 0..3 cancel
  with + − − +), `pair_const`, `tri_four`, `tri_pair`, `five_four`, `six_pair`, `six_four`,
  `mid_pair`, `coin0_D`, `trim_valid`.
* 05:15 UTC. **TESTED** `k6/scripts/coins.py` (first version): coin-grid builder, no search, for the
  ten classes n mod 16 ∈ {0, 8; 3, 7, 11, 15; 1, 5, 9, 13} (pieces = loose + d "trims"
  (q²)^e = q^(2e) at the bottoms of both ladders; trades 4+4 → 3+5 and 6 → 3+3; triples and sixes in
  pairs, fives in fours). Sweep n = 16..6000, exact verifier of N: every covered n ≥ 842 is solved,
  last failure n = 841 (class 9); failures below are trades (too few tall columns), fives (room),
  trims (small columns). Classes n ≡ 2 (mod 4) and n ≡ 4, 12 (mod 16) are NOT covered by
  {loose, trims}: residue obstruction (see INITIAL.md).
* 05:30 UTC. Residue analysis (CAND): whole coins + local balance force |O_t| ≡ 0, |V_t| ≡ 0 (mod 4),
  F ≡ 0 (mod 4), H even, T ≡ 0 (mod 4), and the two grids must agree at the bottom (offset even).
  (|O|, |S|) mod 4 runs through all 16 values with n mod 16. Pieces {loose, trims} reach only the
  classes with |S| − |O| ≢ 2 (mod 4) and need a loose exponent in class n ≡ 2 (mod 4).
* 05:45 UTC. `k6/scripts/molecule.py` (design-time search for seam molecules, exact in τ). Found:
  the **bottom six** (coin {x..x+6} with 2x, 2x+4 is a six of torque 0), five + tilted coin
  (exact, but shifts the ladders by an odd amount: not usable), nothing exact for a single V.
  Class n ≡ 2 (mod 4): "2 becomes the exponent of 4" (4², excess 4, paid by two coins 6 − 10) keeps
  the loose exponent available. **One rule for all 16 classes**: z = top of V iff |O| − |S| odd;
  d = |O| mod 4 trims; bottom six iff then |V| ≡ 2 (mod 4).
* 05:50 UTC. **TESTED** builder rewritten with the uniform rule; all 16 classes verified at
  n = 2000..2014 (exact check). Sweep 3..9000 running. **LEAN** seam identities added to
  `Foursome.lean` (`six0_D`, `fourSq_valid`, `purse`, `five_tilt`).
