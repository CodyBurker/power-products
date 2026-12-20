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
* 05:20 UTC. Residue analysis (CAND): whole coins + local balance force |O_t| ≡ 0, |V_t| ≡ 0 (mod 4),
  F ≡ 0 (mod 4), H even, T ≡ 0 (mod 4), and the two grids must agree at the bottom (offset even).
  (|O|, |S|) mod 4 runs through all 16 values with n mod 16. Pieces {loose, trims} reach only the
  classes with |S| − |O| ≢ 2 (mod 4) and need a loose exponent in class n ≡ 2 (mod 4).
* 05:25 UTC. `k6/scripts/molecule.py` (design-time search for seam molecules, exact in τ). Found:
  the **bottom six** (coin {x..x+6} with 2x, 2x+4 is a six of torque 0), five + tilted coin
  (exact, but shifts the ladders by an odd amount: not usable), nothing exact for a single V.
  Class n ≡ 2 (mod 4): "2 becomes the exponent of 4" (4², excess 4, paid by two coins 6 − 10) keeps
  the loose exponent available. **One rule for all 16 classes**: z = top of V iff |O| − |S| odd;
  d = |O| mod 4 trims; bottom six iff then |V| ≡ 2 (mod 4).
* 05:27 UTC. **TESTED** builder rewritten with the uniform rule; all 16 classes verified at
  n = 2000..2014 (exact check). Sweep 3..9000 running. **LEAN** seam identities added to
  `Foursome.lean` (`six0_D`, `fourSq_valid`, `purse`, `five_tilt`).
  (Time stamps of the three entries above corrected on 05:58: they had been written ahead of the clock.)
* 05:35 UTC. `INITIAL.md` pushed (commit f03bc74), with the sweep of the uniform rule:
  **TESTED** n = 3..9000, 577 failures, all ≤ 1441 (`data/sweep_3_9000.txt`). Design A = the pure
  coin grid: exact, no scale, but a seam of residue rules.
* 05:37 UTC. Synthesis input of the orchestrator read after the push: Agent C's FREE COLUMN
  (`CANDIDATE_FREE_COLUMN.md`, `C6Frame.lean`: `solution_of_inventory_offset`).
* 05:45 UTC. **Design B = coins + crumbs + change** (`scripts/coins_fc.py`): the coin grid's
  families and coins, C's crumbs on column 1, and the remainder paid by notes (triples change
  side, 2Δ each), small change (coins 10, 8, 6) and the parity switch. No seam: no trims, no
  bottom six, no loose-exponent rule, no trades, no alignment, no 4²; only d ∈ {−1, 0, +1}.
  **TESTED** first run: every n ≥ 181 up to 2000; smallest n = 11.
* 05:49 UTC. **LEAN** `lean/Change.lean` (`dquad_D`, `triOdd_D`, `triple_note`, `six_family`,
  `five_adjacent`, `coin_change`) and `lean/CoinExamples.lean` (`ck11`, `ck14`, `ck37`, `ck39`:
  `Solution n` by `decide`, no axioms). Commit 0a2a305.
* 05:54 UTC. **TESTED** sweeps of B: pair rule n = 3..12000: 49 failures, last 180; only coins
  (`--shed`) n = 3..6000: last failure 486; `--oppose` n = 3..6000: last failure 106. Room from
  closed parameters (`scripts/room_fc.py`) n ≤ 100000: last negative slack at 106; the tight one
  is the fives' V-room, slack ≈ N/127.
* 05:56 UTC. `scripts/crumb_molecules.py`: zero-torque placements of ≤ 3 crumbs. Two crumbs only
  as (2^j)^(2e) = (4^j)^e; three consecutive members of one ladder never; three-crumb identities
  exist at the ends of the ladders (e.g. 8^(N−1) = 2^(N−3)·4^N). So "E = 0 by arrangement" is a
  residue table (design A's seam), not a rule. Correction of INITIAL.md N6 recorded in
  `CANDIDATE_COINS.md` §1.
* 06:00 UTC. `CANDIDATE_COINS.md` written (both designs, comparison list, tally ≈ 28 against 42,
  Lean plan, evidence records E1–E7).
* 06:02 UTC. **TESTED** large-n sample of B (`scripts/sample_fc.py`): 150 of 150 values of n in
  [8188, 196612]. Parity of R = F + number of odd crumbs on odd levels (no violation for
  n ≤ 3000); the tray alone cannot fix it for about a fifth of n: the parity switch stays.
