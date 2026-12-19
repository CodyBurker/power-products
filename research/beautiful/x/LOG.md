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
