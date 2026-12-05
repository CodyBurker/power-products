# R1: lowering the threshold of (E1) and (Z) — interim report (2026-12-05)

Stopped early on request (threshold reduction deprioritised). Everything here is Python. Labels:
**CHECKED** means computed exactly by a script for the stated n. **SAMPLE** means only at sampled n.
**CONJ** means a proposal or an expectation, not checked.
Scripts and logs are in this directory. They import the existing modules and change no existing file.

## 1. Why (E1) and (Z) fail below ~7·10⁴

### (E1) (`quantify.py`, `e1var.py`; log `e1var_ideal.log`)

| n | A | M−α | \|S\| ideal | pairs | D_max actual | 2g bound | avail 15⌊(M−α−D)/210⌋ | need 12·pairs | need robust (+198 slack) |
|---|---|---|---|---|---|---|---|---|---|
| 6000 | 11460 | 9550 | 262 | 132 | 728 | 4900 | 630 | 1584 | 2808 |
| 22000 | 41886 | 34905 | 453 | 227 | 2170 | 13140 | 2325 | 2724 | 3960 |
| 50000 | 95394 | 79495 | 603 | 302 | 3654 | 34300 | 5415 | 3624 | 4860 |
| 70000 | 133554 | 111295 | 663 | 332 | 9800 | 36400 | 7245 | 3984 | 5220 |

The binding term is the kill count of **12 per earlier pair** (isolated partners: 6 blocked cells,
2 exclusions each). There are 15 candidate values of o per 210 integers, so each pair consumes
about 170 integers of the range (A/6, M). |S| is about 260–740, which needs M − α ≳ 170·|S|/2.

The two worst-case slacks make this much worse:
- the +198 singleton slack. Measured: |S_actual − S_ideal| ≤ 21 on 763 sampled n (SAMPLE);
- the D bound 2g. Measured: 4900 vs an actual D_max of 728 at n = 6000; 34300 vs 3654 at n = 50000.

Ordering the pairs by decreasing D, or counting the candidates exactly per D (product formula),
changes almost nothing (CHECKED, columns `cnt`/`desc`).

### (Z) (`zparts.py`; real data `real.py`, `sqdist.py`)

1. **(Zb) PRE blocks.** 8 + 3·210 = 638 blocks need |I| ≳ 3060. But |I| ≈ 0.045N, which is 540 at
   n = 6000. Zb fails for every sampled n ≤ 30000 (SAMPLE, step 4000). Any variant that keeps
   Lemma C with PRE = 210 therefore has a threshold ≥ ~33000.
2. **(Z1) s210(e1) ≥ N.** The proof counts only rough 210-squares: W ≈ (rows − 1.5(S+18) − 24)/2 − A/211.
   That is 110 at n = 6000 against 421 real rough 210-squares. The count is then shared by
   D'Hondt over K = 48 types with a window loss of −K. e1 gets about 13% of it.
   The real values at n = 6000 are s210(b)/N = 2.5, 2.1, 2.4 for e1, e2, d5. Most of that comes
   from class squares with max < 210, which the lemma ignores.
3. **(Z3) Λ_b ≈ Σ|coord_b|·(X+1)** ≈ 1.7N for e1. This assumes non-basis residuals up to X;
   the real defect is ≤ X.
4. **(Zr) nbig bound** at n = 6000:

   | term | value |
   |---|---|
   | bound in total | 1543 |
   | cls | 425 |
   | pert | 618 |
   | last | 105 |
   | other | 395 |
   | real nbig | 220 |

   Two over-counts (CHECKED, `nbig2.py`):
   - both pairs of every square with d > X are counted; Σ_d ⌈mult(d)/2⌉ halves this;
   - `last` is double-counted for s·g > X.

   Fixing both: 1444 → 743 at n = 6000 (exact configuration).

## 2. Proposals tested

| # | Change | Kind | Threshold | Status |
|---|---|---|---|---|
| E1-a | exact per-n configuration (actual S, actual D, rough perturbations exact; no 198 / 2g slack), same lemma | sharper lemma | ideal config: holds for all n ∈ [24926, 10⁵]; actual config: holds for all n ∈ [25114, 26645] (contiguous), and on the sample n = 6000 + 97k up to 80000 the last failure is 24818 | CHECKED (ideal contiguous 3000–100000; actual contiguous 23000–26645 + sample) |
| E1-b | non-isolated partners (kill 4 per pair, pairs by decreasing D) | construction | counting holds from 4998 (ideal, contiguous) | CHECKED counting; **construction FAILS** (e2e 3000–12000: 8/10 fail). The row leftovers become T pairs with D = 630…1260 > \|I\| |
| E1-c | per-n partner certificate (≤ ~370 values o; Lean checks o, o+D rough, in (A/6, M), pairwise distinct, no two used cells at distance 210, D ≠ 210) | certificate | wherever the construction works: from 6000 (class sweep: all n in [6000, 77169] OK) | CHECKED (existing sweep). Needs the per-n singleton set in Lean (period tables + exact perturbation) |
| Z-a | exact accounting in z_check (S + 3, no pert term, H = S + 5) | sharper lemma | last failure 42000 on a step-4000 sample (current: 70000) | SAMPLE |
| Z-b | Z-a + orientation (d7, e1): d7 takes the larger in 1 of 4, e1 otherwise | rule | last failure 34000 (step 4000); Zb still fails ≤ 30000 | SAMPLE |
| Z-c | Z-b + all max-210 squares routed to AB types | rule | worse (last failure 58000): non-basis directions lose all 210s, so Z3 (d7) binds | SAMPLE |
| Z-W | **two-stage class grouping** (class-internal squares first, then the leftovers merged globally) + no PRE (blocks dealt by D'Hondt) + per-type rotation orientation + dyadic completeness (Lemma C*: 1 ∈ C and Σ_{c≤2^j} c ≥ 2^{j+1}−1 ⇒ complete) with exact window counts and D'Hondt window shares; s_X(b) ≥ N replaces s210(b) ≥ N | construction + lemma | passes at n = 18000, 24000, …, 60000; fails at 6000 and 12000 (Z3 for e1, e2, d7) | SAMPLE (step 6000, `zwin_sample.log`); window counts were read off the real construction, see below |

Facts behind Z-W:
- Two-stage grouping keeps the construction working: e2e at n = 6000, 12000, …, 60000 all OK
  (`e2e_two.py`, SAMPLE).
- Only 13–48 class squares per n stay irregular (stage 2); the other 741–7964 are stage-1 squares.
- nbig rises slightly: 264 vs 231 at n = 6000.
- Row-internal grouping (shape (210, 420)) is not viable for N < 21000: 420 > X makes every rough
  square big.
- In `zwin.py` the window counts of stage-1 squares are taken from the real construction. They are
  *claimed* (CONJ, not implemented) to be computable per class from the 96-index period pattern.
  The irregular squares (stage 2, partner, T, holes) are never counted in a window and are all
  counted as big.
- Every non-basis direction was counted as incomplete (ρ = X) in most cases. So Z3 is again the
  binding term at small n.

Lemma-N-style *lower* bounds on #squares with max ≤ t are useless for small t (negative values,
`smallsq.py`, CHECKED). Small-coefficient supply must come from exact class-square counts, as in
Z-W, not from Lemma N.

## 3. What Lean would need

- **E1-a / E1-c.** A Lean function for the actual singleton set from the period tables, with the
  parity swap and the bypassed cells handled exactly, proven equal to the construction's set.
  This costs O(#classes · 5 + perturbed classes). Then either:
  - the counting inequality per pair (E1-a), or
  - the partner list check (E1-c), O(#pairs log #pairs).
- **Z-W.**
  - Per class: stage-1 square counts per dyadic window, O(#classes · 5 · 24).
  - The window lemma and Lemma C* (both short).
  - Exact p210 of the rough rows from the partner list.
  - The nb bound.
  - The per-direction chain check, O(K · #windows).
- All of this is per n. Over [N₀, 77170] that is ~7·10⁴ evaluations of about 10⁴ steps each,
  roughly 10–20 CPU-hours at 2.5·10⁴ steps/s (CONJ estimate).

## 4. Summary

The cheaply checkable (E1) condition comes down from 77170 to **≈ 25114** by exact per-n
accounting alone. The perturbation slack and the 2g bound are not what binds; the
12-per-pair kill count is.

Below that, the only route found is a per-n partner certificate, which is valid from 6000.
Non-isolated partners would give 5000 on paper, but they break the top absorption.

(Z) is the harder obstacle:
- exact accounting plus re-balanced orientation reach about 34000–42000 (SAMPLE);
- the PRE-block condition caps any Lemma-C-with-210-blocks variant at about 33000.

The most promising small-n route is **Z-W**: two-stage class grouping, which keeps the
construction working, plus a window-count completeness lemma. It passes from about 18000 on a
coarse sample. It still needs:
- the period-table count of stage-1 squares, implemented and proven;
- a contiguous scan;
- a better Z3 (non-basis completeness) to reach about 6000–12000.
