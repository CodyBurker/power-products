# Independent check of Lemma (E1) — REPORT

Work dir: `/home/cody/pp-indep/verify-e1/`. No access to the author's repository or
to the web. Everything below is computed by the code in `code/` from the written
statements only. Python 3, stdlib only.

Protocol: derived predictions were written to `PREDICTIONS.md` and committed
(`phase 1: independent predictions`) before the comparison pass; the thresholds
themselves were quoted in BRIEF.md, so strict blinding to the target numbers was
impossible — the derivations are independent, the choice of what to compare
against was not.

## Bottom line

**E1 survives.** The per-period count is right (minimum **15**, attained at
**D = 2**, and at the 48 even D coprime to 3·5·7), and the `12 = 6 × 2` step is a
**valid over-estimate** — it cannot produce a false lemma, it only makes the
threshold larger than necessary. The claimed threshold ≈ 25,740 is **confirmed
to within ~3 %** under the reading that every singleton pair consumes a partner
pair: my exact per-pair crossing is at n = 24,929 and the conservative
worst-difference crossing lands in (25,702, 25,755], so 25,740 lies inside the
bracket.

Two caveats, neither fatal:

1. **The statement is missing "D even".** Read literally over D ∈ 1..209, the
   per-period formula is false for all 105 odd D (true count 0, formula 15..48).
   In the construction D is a difference of two singletons of the same parity,
   hence even, so the hypothesis holds where it is used.
2. **The threshold 25,740 only fits `i = |S|/2`** (all singleton pairs). If only
   the even singletons get partner pairs — which is what the construction
   description in `square_architecture.md` says (odd singletons use absorber
   squares) — then the threshold is ≈ 14,400, i.e. E1 holds earlier than
   claimed. Either way the lemma is true above the claimed range; the quoted
   number is not the threshold of the even-only reading.

No off-by-one error was found in `15·⌊(M−α−D)/210⌋`: floor is the correct
number of full 210-blocks in `[α, M−D)` for an arbitrary α, and the bound was
verified against brute force with zero violations (tightest slack exactly 0).
The tightest point is where the author says: at the threshold the ratio
`12i/(15·periods)` reaches 1.00; it decays to 0.72 at n = 40 000 and 0.59 at
n = 60 000.

## 1. Per-period count (task 1)

`code/e1_period.py`, `code/e1_count_check.py`.

For all D = 1..209, brute force over r ∈ [0,210):

- **D odd (105 values): true count = 0**, formula = 15..48. The product over
  {3,5,7} silently assumes the mod-2 factor is 1, which requires `D` even.
- **D even (104 values): the formula is exact in every case** — no dependence
  on "how D's prime factors behave" beyond `p | D`.

Minimum and witnesses:

- min over **even** D = **15**, attained by exactly the 48 even D with
  gcd(D,105) = 1; smallest **D = 2** (then 4, 8, 16, 22, 26, 32, ...).
- min over **all** D = 0 (every odd D).
- even D divisible by a prime: 3 → 30, 5 → 20, 7 → 18, 3·5 → 40, 3·7 → 36,
  5·7 → 24, 3·5·7 → 48.

So the claimed `≥ 1·3·5` is correct exactly on the even D that the construction
produces, and the minimum 15 is attained (not just a bound): D = 2 gives
*exactly* 15 good residues per period, so the constant 15 cannot be improved.

Translation invariance (needed for the interval bound): every 210 consecutive
integers contains exactly c(D) good o — checked for all offsets 0..419 for
D = 2, 6, 210. Direct check of
`#{o ∈ [α,M−D): o,o+D 7-rough} ≥ 15·⌊(M−α−D)/210⌋` over D ∈ {2,4,6,10,14,30,42,
70,210,420,812,1456}, α ∈ {320,321,500,1910,4757,8172,15899,31790,63594} and a
range of interval lengths: **0 violations**, tightest slack 0 (where the
interval is exactly one block).

Verdict: **CONFIRMED for even D; statement defect for odd D.**

## 2. The `12 = 6 × 2` step (task 2)

`code/e1_sim.py`. Row model: blocked(v) = {v−210, v, v+210}; before pair i,
2i cells used; candidate o must be 7-rough with o+D 7-rough. A = 200 000,
α = 33334; 500 placements per run.

Facts that hold by construction and were observed:

- `|blocked| ≤ 3·2i = 6i` in every step (with multiplicity exactly 6i; row
  overlaps only reduce it).
- kills per blocked cell `≤ 2` in every step (max observed exactly 2).
- distinct killed candidates `≤ 2·|blocked| ≤ 12i` in every step — **zero
  violations**, over four different placement strategies.

Measured slack (kills / 12i at the last step):

- D = 2 constant: |B| = 2026, kills = **998 = 2i**, ratio **0.167**;
  **all 998 kills are double-counted** (both o and o+D blocked).
- random D ∈ [2, 0.21A], first-fit: |B| = 2495, kills = 1974, ratio **0.330**;
  max double count 852.
- random D, random-fit (clustered, worst case): |B| = 2965, kills = 3508,
  ratio **0.586**.
- used-cells-only blocking: kills = 805, ratio 0.134 (bound would be 4i).
- D = 210 (excluded by the construction): kills = 177, 129 of them double.

So the crude sum `Σ_b #{o : o=b or o+D=b}` (`sum_per_b`, up to 3554) exceeds the
true distinct kill count (`nkilled` = 1974) by up to ~2×: the bound deliberately
counts each candidate twice when both witnesses are blocked.

Verdict: **12i is justified as an upper bound, and it over-counts.** It is not
an under-count: kills ≤ 2·|blocked| ≤ 12i follows from two trivial inequalities,
independent of the D values or the placement order. The two neighbours *are*
needed for the stated 6i (used-only would give 4i), and 2 kills per blocked cell
does occur, so neither factor is vacuous; but their simultaneous attainment was
not observed (worst ratio 0.586), so the bound is loose by 1.7×–6× in practice.

## 3. Threshold (task 3)

`code/class_scheme.py`, `code/scan_threshold.py`, `code/e1_perpair.py`,
`code/e1_threshold.py`, `code/e1_dense.py`, `code/e1_upper.py`.

Independent reimplementation of the class-scheme singleton count from the
description: hybrid tiling (background `{s,2s,3s,6s}` for `s = 4^a9^b5^c7^d > 1000`
plus the 49 patch tiles), `A` = smallest cutoff with `4·G(A) ≥ n`,
`G(A) = Σ_tiles Φ(A/max tile)`, classes `E_s = s·(A/m(s), A/s]` of 7-rough k,
consecutive pairing, global grouping by difference, odd class → top element,
odd-multiplicity difference → top pair split. The tiling covers every 7-smooth
number ≤ 2·10⁶ exactly once (checked). I take `M = A`; this is forced by the
outline's own analytic line `15⌊0.623A/210⌋` (0.623 = 1 − 1/6 − 0.21).

Validation of the model against numbers quoted in the material:

- `A/(2n)` ∈ **[0.9497, 0.9549]** (author: 0.952–0.955).
- `|S|` over n ∈ [6000, 2·10⁵] ∈ **[260, 986]** (author's measured: 260–935;
  at n = 2·10⁵ mine is 928 vs 935). The low end is exact; the differences are
  consistent with the unknown singleton-position rule and the ignored core. I
  did not fit anything to those numbers.

Thresholds for `15·⌊(A−α−D)/210⌋ > 12i` (last failing n / first n after which
all sampled n pass):

- **all singleton pairs by parity, i = |S|/2, exact per-pair D:**
  last failure **24 928**; all sampled n ≥ **24 929** pass (step 1 on
  [24 500, 27 000], step 11/37 on [27 000, 120 000], 14 819 samples, 0 failures,
  minimum margin after 30 000 is 402 at n = 30 401).
- same, conservative `D = max D` at `i = |S|/2`: crossing in **(25 702, 25 755]**
  (margin −42 at 25 702, +6 at 25 755).
- even-singleton pairs only, exact per-pair D: last failure **14 371**, all
  sampled n ≥ **14 372** pass (step 1 on [10 500, 14 000], step 7 to 40 000);
  conservative max-D version: **15 367**.
- D ≤ 0.21A (analytic worst case): **36 921**.
- crude `|S| ≤ 3Ψ(A,7)+3`, D ≤ 0.21A: no pass up to 40 000 (the outline's own
  analytic condition gives A ≥ 1.9·10⁶, i.e. n ≳ 10⁶).

The claimed **≈ 25 740** sits in **[24 929, 25 755]** — the conservative
worst-difference crossing is within 0.2 % of 25 740, the exact per-pair crossing
is 3 % below it. The bracket width is the uncertainty from the exact
singleton-position rule and from ignoring the core/parity-swap corrections
(≈ 24 cells). The condition is not monotone in n: `|S|` jumps at gadget
boundaries (e.g. 473 at n = 25 702, 476 at n = 25 740, 464 at n = 25 755), which
is why the bracket is quoted rather than a single crossing.

In situ check at n = 25 740, α = 8 172, A = 49 030: the true number of good o in
[α, A−D) is 2 918 for D = 2 against the bound 2 910 (slack 8, the leftover
partial period), 7 473 for D = 1 620 against 2 790 — so the count bound is
exactly the one used, with no hidden off-by-one at the cutoff.

Verdict: **CONFIRMED in the all-singleton-pairs reading; DISAGREES in the
even-only reading (threshold 14 372, factor 1.8 lower than 25 740).** The two
readings differ only in whether odd singletons also receive partner pairs; the
brief's E1 statement says "singleton pairs (by parity)" (all of them), while the
construction description gives odd singletons an absorber square instead.

## 4. Scale / tightness (task 4)

`12i / (15·periods)` at the binding pair:

| n | |S| | pairs | worst (i, D) | 12i/(15p) |
|---|---|---|---|---|
| 24 000 | 450 | 224 | (223, 6) | 0.986 |
| 24 900 | 473 | 236 | (235, 4) | **1.000** |
| 25 740 | 476 | 237 | (236, 2) | 0.973 |
| 30 000 | 485 | 242 | (241, 2) | 0.853 |
| 40 000 | 546 | 272 | (271, 2) | 0.718 |
| 60 000 | 668 | 333 | (332, 2) | 0.585 |

At the threshold the crude inequality is **essentially saturated** (ratio
→ 1), so the constant 12, not a shortage of partners, is what sets the quoted
threshold. Above it, slack grows roughly like 1/n. But because the *true* kill
count is only a fraction of 12i (section 2), the construction itself has
several-fold slack at every n: the threshold is a property of the proof
method, not of the combinatorics.

## Code paths

- `code/e1_period.py` — task 1: all D, formula vs brute force.
- `code/e1_count_check.py` — task 1: direct `15·floor` bound check, block invariance.
- `code/e1_sim.py` — task 2: placement simulation, blocked cells, kills, double counting.
- `code/tiling.py` — hybrid tiling coverage, 7-rough sieve/prefix.
- `code/class_scheme.py` — independent class-scheme singleton count and A(n).
- `code/scan_threshold.py` — threshold under six different i/D conventions.
- `code/e1_perpair.py` — exact per-pair threshold, refined.
- `code/e1_evenonly.py` — threshold when only even singletons get partner pairs.
- `code/e1_dense.py` — dense threshold region and ratio table.
- `code/e1_upper.py` — failures above the threshold (step-1/11 scan to 120 000).
- `code/e1_stats.py` — |S| and A/(2n) ranges.

Reproduce: `python3 code/e1_period.py`, `code/e1_sim.py`,
`code/scan_threshold.py`, `code/e1_dense.py` (≈ 20–50 s each).

## What I did not check

- **The construction itself.** I checked the counting lemma and its use, not the
  gadget identity, the class pairing, the absorbers, Lemma H, the rough-row
  bookkeeping, or the balance step. Nothing here certifies that the partner
  pairs are compatible with the rest of the pipeline.
- **Other users of blocked cells.** The 6i count assumes exactly 2i rough cells
  are in use before pair i. Odd-singleton absorber squares (3 rough cells each)
  and the top cells T also occupy rough cells; if they are placed before or
  interleaved with the partner pairs, the blocked set is larger than 6i and the
  12i bound as stated would be an under-count. The brief's model says 2i, and I
  checked only that model.
- **The exact singleton positions.** I used the outline's proof variant
  ("singleton of an odd class = its top element, leftover pair = top pair").
  The other variant ("positions are spread") changes the D_i and can move the
  threshold by a few percent (my bracket is 24 929–25 755). I did not implement
  the spread rule.
- **Core / parity swap.** I ignored the fixed core (≈ 24 cells, `cores.json`)
  and the parity swap at the bottom of I. This changes A by O(1) gadgets.
- **The D = 210 skip.** A few even-singleton pairs have D = 210 (3 at
  n = 25 740); the construction says not to pair at distance 210, and I did not
  re-pair them. It affects D, not the count i, and the binding pairs have
  D = 2–6, so I do not expect a change, but it is unchecked.
- **Wrap semantics.** I treated all arithmetic as integers with `o` and `o+D`
  in the same real line; I did not model any explicit modulo-210 wrap in the
  construction (the count is periodic mod 210 and the brute force covers
  r + D up to 419, so this should be equivalent).
- **Formal verification.** No Lean, no independent symbolic proof; the
  threshold statements are computational scans, not theorems.
- **n above 120 000.** The upper-range pass is sampled (step 11 above 34 000),
  not exhaustive: 14 819 samples to 120 000, 0 failures, min margin 402 after
  30 000. A dip at an un-sampled n cannot be excluded computationally, though
  the margin grows like 0.0445A − 6|S| and |S| is smooth.
