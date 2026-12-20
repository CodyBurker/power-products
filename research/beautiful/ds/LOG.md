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
