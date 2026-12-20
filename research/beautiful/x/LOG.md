# Agent X — hybrid engine (O4). Log, newest last.

## 2026-12-19/20 — setup
- Read RULES, SYNTHESIS_1, MISSION_ADJUSTMENT_1, D/LOG (frontier, end table), B/SUMMARY, F/SUMMARY,
  G/SUMMARY, C/BALANCE.md (forwarded by the orchestrator).
- Checked by brute force: AP quad {x, x+3d | x+d, x+2d}, 48 placements: x-independent values
  {0, ±3d, ±4d, ±5d} (d = 2, x = 101) — agrees with G/C.
- engine.py v0: State (tiles, z, gadget, ladder), realize() = exact CP-SAT packing over
  compositions per height + construction of the n pairs + exact check of the ORIGINAL statement
  (1..N once, prime exponent vectors equal) independent of the frame.
- First repair/base solver (slot formulation in CP-SAT) far too slow already at N = 128 (no
  answer in 120 s). Replaced by exact cover over enumerated zero-sum tiles (meet in the middle
  on subset sums; size-5 tiles sampled when there are many).
- Small-N facts met (TESTED): N = 64: inventory forced (p, m, q) = (6, 2, 1) — a ladder of 4
  quads cannot exist. N = 128: (11, 5, 2) forced (heights 7 = 3+4, 6 = 3+3 only); the frame
  tiling without ladder is found in 4 s; with 4 ladder quads CP-SAT finds nothing in 60 s.
  N = 96: no frame tiling found in 40 s. N = 66, 130: no gadget column with h_p − 3 ∈ {0} ∪ [3,∞)
  (the n ≡ 1 gadget with a 3-group needs N ≥ ~ 2^9; small classes-1 bases need a 4-group S).
- Implemented Agent C's balance lemma exactly as stated (`balance_C`: explicit bounded orders,
  greedy mirroring, one triple s+v=b switched to its even order and placed last, ladder of two
  AP quads per step 2..2^J with 2^J ≥ 3N/40 + 1). Every stated bound is asserted; violations are
  logged under `C_violation`.

## 2026-12-20 — base states, first chains
- Exact cover over enumerated tiles + two-phase CP-SAT (feasibility, then maximise B's min
  margin from the hint). Base states found and REALIZED (original statement checked exactly):
  N = 256 (class 0, 41 s), 260 (class 2), 262 (class 3); inventory (21–22, 11, 4), reserve 0
  (the feasible exact set at 256 has 2 points: (21,4), (22,5); at 514: 4 points; at 1028: 10).
  Ladder: 2 rungs of step 2, 1 rung each of steps 4..32 (2^J = 32 ≥ 3N/40 + 1); after one
  doubling this becomes two rungs per scale automatically (children of a rung are two rungs of
  double step; the bottom rung is re-cut from one step-2 rung's 8 consecutive odd children).
- Boundary case of C's lemma (not a counterexample to its statement, which assumes entries in
  E(N)): in class 2 the tile {1, 205 | 206} at N = 260 has min-|D| order 204 > 3N/4 = 195
  (C's triple order gives b − a = 204). The honorary exponent 1 is outside C's hypothesis;
  harmless in practice (greedy bound still met), but the lemma should state the class-2 tile.
- B's Theorem E implemented as an independent decision procedure and asserted equal to my exact
  composition CP-SAT on every realize() call (0 disagreements so far).
- Chain from base 256 (seed 1): 256 → 514 (class 0 → 1) WORKS: r = 5 re-tiled tiles, the
  square gadget built locally (p = 13, e = 513, S = 310 + 350 + 366 = 2·513), exact check ok.
  514 → 1028 (1 → 2) FAILS: the zero-sum re-tiling exists (without packing) but no re-tiling of
  ≤ 8 nearby tiles / eighth-site tiles / up to 20 "steering" tiles reaches an EXACTLY packable
  inventory. Diagnosis: the children carry p = 79 triples (+ q = 18 fives) while every exact
  packing at 1028 needs p ≥ 85. A triple s + v = b needs a small element s < N/2 and an even
  v: re-tiling near the high chain ends (Ohi, Chi) can never make triples; the deficit (+6
  triples) is a global drift of the band, i.e. B's zero-reserve obstruction, met for real.
