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

## 2026-12-20, entry 2 — Phase 2: reading, re-implementation, proposals

* Read SYNTHESIS_1, CLOSURE.md (primary layout §4.1), TILING3 §1–3, 6, 7, UNIFY.md, ROUND2.md,
  H's STORYBOARD, LN's SUMMARY; later MISSION_ADJUSTMENT_4 (Lean-first), LEAN_MAP, COMPARISON,
  SQUARE.md, CL's PARITY.md.
* `scripts/build.py`: my own implementation from the text (fold, slide, sixes, square, 1-triple,
  leftover, closure with hole pair / window quad / re-cut, packing by height mod 4, parity
  switch + greedy + bank), exact verification. First run: every n in [438, 700] ok. Sweeps:
  [438, 4000] and [4001, 8000]: 0 failures. Failures for n < 438: 109 values in [3, 437]
  (everything below 39; from 123 on only n ≡ 1 mod 4, square in a used block).
* Found: the rules work unchanged at n = 39 (smallest), so the worked example can be the real
  mechanism. Feature table for small n in LOG of the run (n = 83: every generic ingredient).
* Proposal P1 (free sixes): implemented as `--free6`. First version took the O-blocks from the
  bottom of the merged run: 25 spurious failures up to 1500 ("O-block not available": the lower
  part of the run is short) — dead end of that *choice*, not of the idea; taking them from the
  top of the run: [438, 3000] and [3001, 8000] 0 failures. No "odd run" failure ever occurred,
  confirming that slide (t) is not needed once the six block is gone.
* P2 (leftover = top of the odd gap): `leftover_rule.py`, [438, 2000], both variants, 0
  mismatches. Afterwards found the same laws (L2, L3, "the sink takes the odd tops") in CL's
  PARITY.md; credited there.
* Orchestrator's note (Lean-first): all deliverables labelled PRELIMINARY; LEAN names attached
  to stages/scenes; proposals ranked by formal saving.
* Wrote FIVE_SENTENCES, ONE_PAGE, NARRATIVE, EXAMPLE, STORYBOARD, CONCEPTS, SUMMARY.
* Not done: positional inequalities for P1 on paper; example for n ≡ 2 (mod 8).
