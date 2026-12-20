# OBSTRUCTIONS — impossibility results and why simpler approaches fail

Each entry: statement, status (PAPER / TESTED / REFUTED-under-assumptions), the exact
assumptions, and what would make the obstruction disappear. Do not generalize the failure of one
construction into the failure of an approach (MISSION §11).

## Baseline (2026-12-19)

- N1: a zero-sum signed group of odd size cannot live in a window of ratio < 2 around one value;
  odd columns need exponents at two scales.
- N2 (density heuristic): interval induction and "scale a solution of [1, N/2] by 2" both fail on
  base density (≈ 23% resp. ≤ 33.5% against the 50% needed); Solution(n) → Solution(n+k) by
  local extension fails (new top numbers have no multiplicative partners).
- N3: with the extra local rule for L = 4 columns the residual is infeasible for n = 19, 35, 51.
- Doubling experiment: rebalancing with the (2|1) exchange only fails at size 4 (needs a triple).
- R3 (above): the pure scheme is exactly critical; n ≡ 1 (mod 4) needs a gadget.


## New obstructions (newest last)

(none yet)

### Round 1 (2026-12-19). Each entry: statement — assumption that it needs.
- C4 / T11 (Agents C, F; PAPER for N > 2115, TESTED 496 ≤ N ≤ 40000): no design in which every
  tile is self-cancelling — any tile alphabet; only the even-exponent budget is used.
- T4 (F): a length-3 column is never 2-adically balanced — column rule.
- T5 (F): an odd new exponent cannot be absorbed by re-tiling alone; column 1 carries the parity.
- T6/T7 (F): no family of column-rule designs is closed under n → 2n+1 (n ≡ 1 needs the square);
  corrections at heights 3–6, 8 are never local to the doubled pair.
- T8 (F): the minimal triple {m−2, m+2 | 2m} on all length-3 columns is impossible for
  N mod 32 ∈ {4, 6, 12, 20}.
- T9 (F): with minimal triples everywhere, 6-/7-groups are forced.
- B-NEG (B): with exactly doubling supply and no creation of odd tiles, a zero-reserve inventory
  dies at the first positive digit correction; children of quads never yield a 3 + 5.
- N-A1..3 (A): pair-local moves cannot feed the tallest column; no canonical history-free packing.
- H-F2, H-F7 (H): a column 1 holding only odd singles cannot fill column 3 after doubling; at
  N = 32 the doubled tiles cannot be repacked at 64 without changing a tile (base needs
  flexible columns).
- E (E): reflection x ↦ N+1−x fixes no solution (n ≤ 8); quads alone cover at most 4/15 (one
  level) / 0.556 (two levels) of the demand.
- Round 2 (2026-12-20): H — unused odd tiles cannot in general be re-cut into quads (no discard
  in packing; closed by B's exact Theorem E). F-A2 — all of E ∪ {1} tiled is impossible for
  n ≡ 6 (mod 8). F-A3 — a 3-cell square piece is impossible for 34 values N ≤ 346. F-D1 — no
  transition is pure doubling. F-D2 — below B's reserve threshold the doubled inventory misses
  the unique packable one. D — quarter-site repairs cannot perform 1 → 2, 1 → 3 (eighth sites
  needed). G/E — one triple orientation holds ≤ N/16 triples.
