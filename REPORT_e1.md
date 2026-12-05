# REPORT (E1) — independent check of the singleton / blocked-cell count

All numbers below were produced by the code in `code/` (stdlib Python only) from the lemma
statement and the construction description in `spec/research/`.  No use of the author's
repository, no web.  A concurrently running sibling agent shares this worktree; my phase-1 file
is `PREDICTIONS_e1.md`, its predictions are in `PREDICTIONS.md`, and this report is the E1 check.

## Bottom line

**E1 survives.**  The per-period count, the floor bound, and the `12i` step are all correct as
upper/lower bounds in the direction used.  The single statement-level defect is that the
per-period formula silently assumes **D even**: for odd D the true count is 0, not >= 15.  In the
construction D is a difference of same-parity singletons, so D is even and the lemma is safe as
used.

**The claimed threshold is confirmed under the reading that makes it meaningful.**  My
independent class-scheme reconstruction gives |S| = 260 at n = 6000 and 928 at n = 200000
(the stated measured range is 260–935), and the conservative crossing of
`15·⌊(A−α−D)/210⌋ > 12i` is

* last failure n = **25,772**, first n with every larger n passing = **25,773** (dense scan,
  i = number of singleton pairs, D = largest actual difference), and **25,748** on a step-29
  grid;

versus the claimed **≈ 25,740** — agreement to 0.1 %.  The tightest surviving point has
`12i/(15·periods) = 0.9989`.  So the argument is not loose at the threshold; it is saturated.

Caveat that matters for the write-up: the 25.7k figure is only reproduced when `i` counts **all**
singleton pairs, `i = |S|/2`.  If only even singletons get partner pairs (as
`spec/research/square_architecture.md` §"Class scheme" step 3 says — odd singletons go to
absorber squares), then `i = #even/2` and the true threshold is **11,013–15,367**.  The lemma
still holds at 25,740 in that case, so E1 is not endangered; but the sentence "fails below
≈25,740" would then be describing the wrong crossing.  The two construction descriptions
disagree on this point.

## 1. Per-period count (D in 1..209)

`code/e1_period.py`, `outputs/period.txt`.

* **Even D: the formula is exact for all 104 even values.**  0 mismatches with
  `#{r mod 210 : gcd(r,210)=gcd(r+D,210)=1}`.
* **Odd D: the true count is 0 for all 105 odd values**, formula says 15–48.  `r` must be odd
  (gcd(r,210)=1), so `r+D` is even and cannot be 7-rough.  The printed product omits the
  p = 2 factor, which is 1 for D even and 0 for D odd.
* **True minimum over even D = 15**, attained by exactly the 48 even D coprime to 105 —
  **D = 2** is the smallest (also 4, 8, 16, 22, 26, …).  No even D gives fewer; odd D give 0.
* Even D divisible by primes: 3 → 30, 5 → 20, 7 → 18, 15 → 40, 21 → 36, 35 → 24, 105 → 48.
* "Wrap"/`r=0`: no issue.  The set is periodic mod 210, `r=0` is excluded by gcd, and every
  210-consecutive block contains exactly c(D) good o (verified for D = 2, 6, 210).  Hence
  `#good o in [α, M−D) >= 15·⌊(M−α−D)/210⌋` for arbitrary α; brute check over α including
  non-multiples of 210: 0 violations.  The bound is attainable with slack 0
  (α=320, M=531, D=210 gives 0 ≥ 0), so there is no hidden slack and no off-by-one in the
  floor — the floor correctly drops the partial period.

Verdict: **CONFIRMED for even D**; **DISAGREES (formula false, count 0) for odd D**.  Fix:
state "D even" (automatic here) in the lemma.

## 2. The `12 = 6 × 2` step

`code/e1_sim.py`, `outputs/sim.txt`; direct simulation on A = 200,000, α = 33,334, 500 placed
pairs, five D/placement policies.

* `|blocked| = |used ∪ (used ± 210)| ≤ 3·|used| = 6i`.  Trivial; equality with multiplicity,
  overlaps only reduce it (observed |B| = 2,495 for 2i = 998 used cells, ≤ 6i = 2,994).
* Each blocked cell b forbids `o = b` and `o = b − D`: at most 2 candidates.  Therefore
  `kills ≤ Σ_b kills(b) ≤ 2|B| ≤ 12i`.  Double counting (both o and o+D blocked) can only make
  the true distinct-kill count **smaller**.
* Measured: `kills ≤ 2|B|` and `kills ≤ 12i` in **every** step of all five policies; actual
  `kills/12i` ≤ 0.586 (random placement), 0.330 (first-fit random D), 0.167 (D = 2).  Max kills
  of one blocked cell = 2 (attained).  Double counting is large: for D = 2 every killed candidate
  is counted twice (`ndouble = nkilled = 998`), for D = 210 one used cell kills one candidate
  twice.
* The two neighbours are needed only for the isolation rule, not for the inequality: with
  used-only blocking the bound would be 4i and measured kills/12i ≈ 0.134.

Verdict: **`12i` is a valid over-estimate — not an under-count, no factor-of-two error.**  It is
loose by roughly 2–3× against the measured kill counts (≤ ~8i, often ≤ 4i).  It is nonetheless
the binding step: replacing 12 by 8 moves the threshold from ~25.7k to 15,250, by 6 to 9,653,
by 4 to below 8,000.

## 3. Threshold of `15⌊(M−α−D)/210⌋ > 12i`

`code/tiling.py`, `code/class_scheme.py`, `code/e1_threshold.py`, `code/e1_fine.py`,
`code/e1_sensitivity.py`; outputs `outputs/class_table.txt`, `out_threshold_scan.txt`,
`out_fine.txt`, `outputs/sensitivity.txt`.

Model (from the written description): hybrid tiling (verified: the 49 patch tiles plus the
background `{s,2s,3s,6s}` cover every 7-smooth number ≤ 2·10⁶ exactly once, no overlaps);
A = smallest cutoff with `4·G(A) ≥ n`, `G(A) = Σ_tiles Φ(A/m)`; M = A; α = ⌊A/6⌋+1; classes
`E_s = s·(A/m(s), A/s]` of 7-rough k; consecutive pairing; global grouping by difference; odd
class → top element; odd-multiplicity difference → top pair split.  Sanity: A/(2n) = 0.952 at
n = 25,740 and 0.954 at n = 2·10⁵ (stated 0.952–0.955), and |S| = 260 at n = 6000, 928 at
n = 2·10⁵ (stated 260–935).

Thresholds (smallest n such that every n' ≥ n passes; dense scans):

| what `i` counts | D used | threshold n |
|---|---|---|
| all singleton pairs (i = |S|/2) | largest actual difference | **25,772** (grid 29: 25,748) |
| all singleton pairs | per-pair actual D, position order | 24,929 |
| all singleton pairs | D = 2 | 24,907 |
| all singleton pairs | D = 0.21·A (analytic bound) | 36,921 |
| even-singleton pairs only (i = #even/2) | largest even difference | 15,367 |
| even-singleton pairs only | per-pair actual D | 11,013 |

Failures are genuine just below the crossing (not a scan artefact): dense scan 23,500–27,000
finds failures at 25,740 itself (margin −54 for the conservative reading), last at 25,772.
The margin is **not monotone in n** (D_max fluctuates: 1,620→1,710→…), which is why the exact
threshold has to be scanned rather than estimated analytically.

Verdict: **CONFIRMED at ≈25,740** under the stated "singleton pairs (by parity)" reading, to
0.1 % (my 25,748–25,772 vs 25,740).  **The true threshold is 11–15k if only even singletons are
paired**; then the claimed figure is a conservative over-estimate of where E1 starts to hold,
which does not weaken the proof but misplaces the tightest point.  The threshold is **not**
≈10⁶: the crude a-priori bound |S| ≤ 3Ψ(A,7)+3 would put it there, but the actual |S| is ~3×
smaller, and 25.7k is where the real count crosses.

## 4. Tightness `12i/(15·periods)`

* Just below/at the crossing the ratio is 0.999–1.02 (n = 25,605: 0.9989; n = 25,740: 0.977
  with D = 2, 1.019 with D = D_max).  The argument is **saturated**, not slack.
* Above the threshold it decays like 1/n: 0.86 at n = 30,000, 0.72 at 40,000, 0.59 at 60,000.
* With the true measured kill counts (≤ ~4–6i) the same inequality would have ratio < 0.5 at
  n = 25,740 and would pass from ~10–15k.  So the factor 12 is the sole reason the threshold is
  as high as 25.7k.

## Verdicts

| item | verdict |
|---|---|
| per-period min 15, D attaining it | **CONFIRMED for even D** (min 15 at D = 2 and the 47 other even D coprime to 105); **formula false for odd D (true count 0)** |
| floor bound `15⌊(M−α−D)/210⌋` | **CONFIRMED**, valid for arbitrary α, no off-by-one, attainable |
| `blocked ≤ 6i`, `2 kills` each ⇒ `12i` | **CONFIRMED as over-count** (safe); loose ~2–3× |
| threshold ≈ 25,740 | **CONFIRMED (25,748–25,772)** under i = all singleton pairs; **11,013–15,367** under even-only pairing |
| ratio 12i/(15·periods) | reaches ~1 at the threshold; decays like 1/n above |

## What I did not check

* The author's implementation and scan, and the exact "positions are spread" rule for
  singletons.  I used the deterministic proof-variant (top element / top pair); a different
  choice changes individual D_i and can move the crossing by a few hundred in n.  The
  agreement to 0.1 % is therefore evidence, not proof, that their scan uses the same counts.
* The core / parity-swap bookkeeping (z ≈ 24 cells) and the top interval I.  A was taken as the
  smallest cutoff with `4G(A) ≥ n`; including the core shifts A and |S| slightly.
* Class s = 1 (rough rows), the T-set of ≤ 48 top cells, the absorber-square step for odd
  singletons, and Lemma H.  If odd singletons are absorbed rather than paired, the `i = |S|/2`
  reading is wrong and the effective threshold is the even-only one.
* The analytic claims for A ≥ 1.9·10⁶ (Ψ bound, singleton spacing ≤ 0.104A, D ≤ 0.21A) were
  used only as a comparison point, not re-derived.
* The balance lemma (Z), capacity (B), Lemma H, and any Lean formalisation.
* The actual greedy placement of partner cells in the real construction: my simulation uses
  synthetic D sequences on one fixed A = 200,000.  It establishes the inequality
  `kills ≤ 12i` (which is also immediate), not that the real process never runs out of
  partners for other reasons.
* Whether D = 210 can really always be skipped; I only note the count there is 48, so skipping
  it only makes the bound harder, never easier.

## Code paths

```
code/e1_period.py       per-period count vs formula, all D in 1..209
code/e1_count_check.py  brute check of 15*floor(...) over alpha/M/D grid
code/e1_sim.py          blocked-cell / kill simulation
code/tiling.py          hybrid tiling coverage check, Phi sieve
code/class_scheme.py    class-scheme singleton count and even-pair check
code/scan_threshold.py  several threshold readings (first pass)
code/e1_threshold.py    threshold scan, ratios
code/e1_fine.py         dense scan 23,500..27,000, exact crossing
code/e1_sensitivity.py  threshold vs kill factor c in {12,8,6,4}
outputs/                raw program output
```
