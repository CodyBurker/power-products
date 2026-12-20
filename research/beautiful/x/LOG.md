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

## 2026-12-20 — steering, the small-odd budget, inventory simulation of D2's recursion
- Steering by local moves (`steer` in engine.py): random groups of 2–3 neighbouring tiles
  (chain neighbours, twins, and "triple-completing" groups {tile(s), tile(v), tile(s+v)}),
  all exact re-coverings of their union, recorded as inventory deltas (Δp, Δq). At the failing
  step 514 → 1028 (need (Δp, Δq) = (+7, −1)): 3000 groups gave 2290 moves (−3, +1), 148 moves
  (−1, −1), 103 moves (−2, +2) and **no move with Δp > 0** (TESTED, data/chains.jsonl).
- Reason (TESTED on the base states, PAPER-easy): with S = odd ∩ (N/4, N/2] (|S| = N/8), every
  zero-sum triple contains an element of S (G) and an even element (E). In the CP-SAT base
  tilings at N = 256, 260 ALL 32 elements of S are already inside odd tiles (15 triples s+v=b,
  6 triples s+s'=v using two, 4 fives, 1 quad). So no re-tiling of existing tiles can create
  triples unless it also destroys one: the triple count is pinned by the small-odd budget, and a
  deficit of triples forced by the packing (digit corrections, lost end children) cannot be
  repaired locally. Converting an s+s'=v triple frees one s — the only "slack".
- **Consequence:** the reserve has to be carried in the TILING (spare small odds in quads, or
  equivalently packing margin), not created by repairs. This is B's reserve, now with a concrete
  arithmetic reason why it cannot be manufactured on demand.
- inv_sim.py: D2's recursion at inventory level, (p,q)(N') = 2[(p,q) − γ_old] + γ_new with
  D2's γ table, EXACT feasibility by Theorem E (CP-SAT), heights in D's class conventions
  (col 1: t, t−1 for n ≡ 6 mod 8, t+1 for n ≡ 1 mod 4; asserted equal to the element count).
  A first scan with γ_old = 0 at the base killed every n ≡ 0, 4, 6 (mod 8) base at the first T0:
  wrong mod 4 (the element count forces γ_old = γ of the transition INTO the base's class:
  the base must itself look like the output of a transition). With γ_old = γ(parent class →
  class): every even N₀ ∈ [1000, 1040] has an exactly packable (p, q) all of whose 64
  depth-6 descendants pack exactly (TESTED).
