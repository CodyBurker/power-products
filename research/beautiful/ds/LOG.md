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

## 7. Later runs
| what | implementation | range | failures | file |
|---|---|---|---|---|
| SS with B1 (even orders) | `ss.py --even` | every n ∈ [870, 12000] | 0 | `data/ss_even_870_12000.txt` (`COMPLETED`) |
| SS margins and device counts | `margins.py 4096 12000 5` (exact check inside) | 1581 values | 0 | `data/ss_margins_4096_12000_step5.txt` |
| B1 on free sixes, small n | `b1.py 3 437 --free6 -q` | [3, 437] | 106 (unchanged builder: 106) | not stored |
| big-integer products (not only prime by prime) | `ss.py N --even`, N = 1000, 1001, 1002; `b1.py 1001 --free6` | 4 values | 0 | not stored |

Mistake recorded: a sweep `b1.py 8001 60000` was started by error and stopped before it ran
(my `pkill` also stopped the wrapper of the same command; the two sweeps were re-run cleanly).

## 8. Dead ends inside SS (so nobody repeats them)
* T odd, adjacent runs: impossible (class count mod 4). Gap of one element between the runs:
  the stranded number g = b₀ + 2T cannot be absorbed by (a) one of the fives' runs (needs F odd),
  (b) a lone fold triple σ + 2σ = 3σ (3σ lands within O(log N) of the y-run, on either side),
  (c) a long quad with the bottom of B (partner pair lands inside W2 or B), (d) a lone five
  (four boundary elements, one equation: no). A seven "five + domino" strands a single as well.
* The bottom V-gap has δ/2 elements whatever is done: labels start at 2b₀ + 2δ. Fives' v cannot
  go below the labels (v₀ ≥ 78N/120 is forced by y ≤ N). Hence rule (d).
* Labels at the top of V (slide high in S) leave no room for the fives' three runs above N/2.
* The square cannot sit in gap A (always δ elements, even); it sits in B.

## 9. Not done
* No paper proof of the position inequalities of SS from Lemma C3 (only TESTED margins).
* The square rule of SS (7N/8) is untuned; it alone sets the threshold 870.
* L6 (another architecture): no concrete idea, no time spent.

## 10. After adjustment 6: SS tightened, Lean scratch files
* Square rule of SS: (1,1) fails sporadically up to n = 4857 (the hole meets the window quad, or
  p² = N − 1 is the loose exponent); (7,8) last failure 869; **(15,16) last failure 489**; adopted.
  `data/ss_sq1516_even_30_12000.txt` (11825 ok, 146 failures, last 489, COMPLETED) and
  `data/ss_sq1516_even_samples.txt` (757 + 65 samples, 0 failures).
* B1 on free sixes, samples: `data/b1_free6_samples.txt` (865 to 40000, 65 to 300000, 0 failures).
* Lean (single files, `lake env lean` in the audit-slide tree): `SSIdentities.lean` (identities,
  torque parity lemma), `Example32.lean` (`ss32 : Solution 32`), `Closeups.lean` (ss34, ss48,
  ss52, ss94, ss129), all compile; the solutions depend on no axioms. Generator of Closeups:
  `example.py` output pasted with `valid := by decide`, `eqProd := by decide`.

## 11. One common operation (adjustment 6, item 1)
Read U's UNIFY.md (ghost corner). Added the head rule and the free/anchored split
(INITIAL.md §2). Then asked whether the ghost can be a real cell. Count that started Q4:
#{odd c : N/8 < c ≤ N/4} = #{multiples of 16 ≤ N} = N/16 exactly (N = 8192, 20000, 100000).

## 12. Candidate Q4 — trail
1. `q4.py`: class n ≡ 0 (mod 16) only (all runs split into windows; column 1 takes the top
   window of O′). n = 256, 320, 1024, 4096 passed at once. Sweep n = 16..6000 step 16:
   failures only 16, 32, 48, 80 (two coins).
2. `q4x.py`: exploratory, searches the end zone for each n (NOT a candidate; used to see which
   end games exist). 31 of 32 classes at n = 320..351.
3. Obstructions met and how they went away: number of odd exponents odd / V count / strays
   ≡ 8 (mod 16) → j free in 0..3 and B-groups of three and six; n ≡ 2 (mod 4): column 1 = {1, 2}
   cannot be neutral → 1^4 · 2^8 pays one unpaired window; n ≡ 3 (mod 4): 1^8 · 4^s = 2^(2s)
   needs v₀ = 2s₀ (half the classes) → the twisted top window with 1^z · 2^8 · 4^N.
4. `q4t.py --find 640`: one row per class by bounded search (23 → 27 → 31 classes as heads
   were added); class 6 by the wide search at n = 646. Rows are written relative to N.
   `q4t.py` then builds from the rules and the table only; it asserts that the leftover pool
   and its charge are the row's.
5. Coins: 8 → last failure 159; 2 → last failure 154 and smallest passing n = 93.

| check | range | result | file |
|---|---|---|---|
| `q4t.py`, two coins | every n ∈ [8, 12000] | 11887 ok, 106 failures, last 154, COMPLETED | `data/q4t_8_12000.txt` |
| the same | 12001..40000 step 37 | 757 ok, 0 failures, COMPLETED | `data/q4t_sample_12001_40000_step37.txt` |
| the same | 40001..300000 step 4001 | 65 ok, 0 failures, COMPLETED | `data/q4t_sample_40001_300000_step4001.txt` |
| the same | 1000000..1000031 | 32 ok, 0 failures, COMPLETED | `data/q4t_1000000_1000031.txt` |
| `q4t.py`, eight coins | every n ∈ [40, 12000] | 11867 ok, 94 failures, last 159, COMPLETED | `data/q4t_40_12000.txt` |
| capacity (`q4_margins.py`) | 4096..12000 step 5 | least spare 369 windows (n = 4106) | printed |
| `Q4Identities.lean` | | compiles; axioms: propext | |
| `Q4Examples.lean` (n = 64, 93) | | compiles; no axioms | |

Lean note: `ring` does not relate 8^k to 2^(3k) when 8 is a numeral. The identities are proved
for a general base t (`window_A_gen` …) and then read at t = 2 with `norm_num`.

## 13. Dead ends and non-gains around Q4
* Fours only (number of B-columns forced ≡ 0 mod 4, no six, no three): 28 of 32 classes have a
  row (n ≡ 3 mod 8 do not, within the search bounds), with up to 5 end quads. Relocation.
* Table by n mod 16: the lengths of V and M are periodic mod 16 and 32, and the alignment at
  the lower zone border of O′ is periodic mod 32. 8 of the 16 pairs (r, r + 16) have the same
  row up to j. Not reduced further.
* Leftovers at the bottom of the runs instead of the top: they sit at three different scales
  (N/4, N/2, 16), so no identity relates them. The top is the only place.
* Smaller n: the rules need about 36 windows; below n = 93 nothing passes. n = 64 passes with
  `q4.py` and one coin; n = 16, 32, 48 do not (two or four B-columns cannot form a block).

## 14. Not done
* No paper proof of Q4's alignment, block count or remainder bound; no rule for the table.
* No Lean beyond identities and example solutions.

## 15. Later on Q4
* The three is a fixed rule: O′-windows 0 and 2 against V-window 1 (least members s, s + 16,
  2s + 16; V begins at 2s). Checked: the first-match lookup returned (0, 2, 1) for every n in
  [155, 6000) and every class that uses it. `three_of` now is this rule; sweep [8, 12000]
  re-run with identical result (11887 ok, 106 failures, last 154); samples re-run.
* Use of the B-groups with the present table (n = 640..671): number of B-columns ≡ 0 (mod 4)
  in 6 classes, ≡ 1 in 14 (three + six), ≡ 2 in 2 (six), ≡ 3 in 10 (three).
* Alignment lemma for O′ (CANDIDATE_Q4.md §6): predicted against `cut_all` for n ∈ [100, 3000),
  j ∈ 0..3, bO ∈ 0..3: 46400 cases, 0 mismatches.
* Fours only, wide search for n ≡ 3 (mod 8) (n = 643, 651, 659, 667): not found. There the j
  that makes the number of B-columns a multiple of 4 gives L ≡ 3 (mod 4), the one bad case.
* `Q4Parallelogram.lean`: the parallelogram lemma ((αδ)^d = (βγ)^d), the column as a special
  case, the box identity; compiles (propext).
* Column 1 can balance itself only if 1 + … + k1 is even (k1 = 3, 4); that is why n ≡ 2, 3
  (mod 4) need 2^8 or the twisted window.
* Capacity of the sign-greedy (estimate, not used): the A-windows carry about 1.6 N in total
  (M: N, V: N/2, O′: N/8), so a head charge of order N could be absorbed; no head needs it.
