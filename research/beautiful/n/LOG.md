# LOG — Agent N (narrative), branch `exp/beauty-n`

## 2026-12-20, entry 1 — cold start (Phase 1)

Read only: `MISSION_ADJUSTMENT_3.md`, `RULES.md`, `PowerProducts.lean` (the statement). Did NOT open
any construction file. Worked from the bare puzzle:

* exhaustive enumeration n = 3..7 (`scripts/cold3_enumerate_small.py`): 1, 2, 2, 77, 214 solutions;
  column-type (zero signed exponent sum in every column of odd part m > 1): 1, 2, 0, 6, 0.
* forced-exponent count (`scripts/cold1_forced_count.py`): #{x ≤ 2n : odd part > n/2} − n =
  0, 0, +1, −1 for n ≡ 3, 0, 1, 2 (mod 4), n ≤ 40.
* tile census (`scripts/cold6_tile_census.py`): triples → n/6, 5-tiles → n/30, quads → n/12; the
  naive triple layout (A | B → C) needs T ≤ n/6: exactly critical (fails at n = 10000 by one).
* n = 32 solved by hand design + a tiny search for the two special columns, verified exactly
  (`scripts/cold5_n32_by_hand.py`).
* dead end: a naive CP-SAT model of the column scheme (4n² booleans) does not decide n ≥ 9 in 20 s;
  abandoned, hand design is faster.

Result: `COLD.md`. Stuck points S1 (±1 count / square), S2 (uniform layout with even leftovers),
S3 (constants in the balance estimate), S4 (5-tiles need small elements).
