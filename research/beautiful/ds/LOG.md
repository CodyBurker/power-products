# LOG — Agent DS (deeper simplification), 2026-12-20

Branch exp/beauty-ds (from origin/master 310eb16). Test bed: `build.py` = Agent N's builder
(origin/exp/beauty-n, unchanged copy); `ss.py` = candidate SS.

## 1. Reading (no new result)
NARRATIVE (A1–A7), UNIFY (Prop. R, family of §1.5, Theorem N, F1–F6), PARITY, FREE6, OBSTRUCTIONS.

## 2. Counts that kill "one family = the fold" (PAPER)
* A triple has exactly one element of V. Fold s + v = b: v = b − s < 3N/4. Slide s + b = v with
  b > N/2: v > 3N/4. So each of the two families of the verified design owns half of V (N/16).
* Columns of height exactly 3 number ⌊N/16⌋ + b₂ and need a triple each. So the fold alone is
  critical already for the height-3 columns, whatever is done with fives, sixes and sevens.
* The slide with right ends allowed in S ("single slide", U §1.5) needs 3T ≤ 2|S|. With the
  fives made from slide triples (T = m ≈ N/12) this is U's critical case; with fives that use
  no slide triple (T ≈ N/15) the slack is N/40 elements of S.

## 3. Candidate SS: single slide + run fives (TESTED)
Idea: "runs add up". Steps of the two chains are 2 (O) and 4 (V).
* triple  x + (x + 2δ) = 2x + 2δ               : 2 + 2 = 4
* five    x + (x + 2F) + (x + 4F) = y + v       : 2 + 2 + 2 = 2 + 4   (no element of S needed)
* six     (w + 4) + x + y = w + (x+2) + (y+2)   : 4 = 2 + 2 (free six, unchanged)
Layout from the bottom of the O-chain: T_s left ends, [2 free if δ = T_s + 2], T_s right ends,
3F numbers for the fives; then a gap of exactly δ, the F numbers y, the top gap. V: a gap of
δ/2, the T_s sums, the F numbers v, the top gap.
Type constraints found on paper before coding: x + x' ≡ 2 (mod 4) forces δ even, so adjacent
runs need T_s even ((h'): 8 = 3 + 5 instead of 4 + 4 on one column when the count is odd); the
bottom V-gap has δ/2 elements, so δ ≡ 0 (mod 4) ((d): δ ∈ {T_s, T_s + 2}).
First run: n = 4096..4103 all pass the exact check (first attempt, no tuning).

## 4. Test record (exact check = build.verify: permutation of 1..2n and prime-by-prime equality; no search, no fallback)

| what | implementation | range | failures | completion line / file |
|---|---|---|---|---|
| SS (odd fives, parity switch) | `ss.py` | every n ∈ [30, 2000] | 198, last at n = 869 (reasons below) | `data/ss_sweep_30_2000.txt` |
| SS | `ss.py` | every n ∈ [2001, 12000] | 0 | `data/ss_sweep_2001_12000.txt` (`COMPLETED`) |
| SS | `ss.py --step 37` | n = 12001, 12038, … ≤ 40000 (757 values, all residues mod 16) | 0 | `data/ss_sample_12001_40000_step37.txt` |
| SS | `ss.py --step 4001` | n = 40001, …, ≤ 300000 (65 values) | 0 | `data/ss_sample_40001_300000_step4001.txt` |
| B1 on free sixes (even orders, no parity switch) | `b1.py --free6` | every n ∈ [438, 8000] | 0 | `data/b1_free6_438_8000.txt` |
| counts behind the L1 kills | `counts.py` | every n ∈ [438, 6000] | — | `data/counts_438_6000.txt` |

SS failures below 870 by reason (n ∈ [30, 869]): square p² ≤ 7N/8 lands on the y-run (62; the
last ones), no column for the trade (h') (52, small n), no V-domino in the top run for the
window quad (39), odd run (29), window O-pair (13), slide (2), greedy (1). The square rule
(largest odd p with p² ≤ 7N/8) is untuned; it is what sets 870.

## 5. Free sixes below 438 (N's `build.py --free6`, n ∈ [3, 437]; scratch run, 106 failures)
* n ≢ 1 (mod 4): last failure n = 122.
* n ≡ 1 (mod 4): last failure that is not the square: n = 85; the 30 failures in [209, 437] are
  all "p² (largest odd square ≤ n) is not in R1".
So the threshold 438 of the rules is the square rule alone; everything else works from 123.

## 6. B1: every tile can be stacked with even torque (PAPER + TESTED)
D(tile) = Σ position · sign · exponent ≡ Σ of the positions of the odd exponents (mod 2).
Triple: even exponent in the middle. Five: s, v, b+4 on positions 4, 0, 2. Free six: already
even. Quads within one chain: always even. A quad with two odd exponents (window quad, hole pair
against a V-domino): the odd exponents two cells apart. Then Σ D is even with no parity switch.
