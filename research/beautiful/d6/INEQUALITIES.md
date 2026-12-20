# D6 — INEQUALITIES: the capacity layer of Free Sixes, consolidated (Agent D)

Status words: **LEAN** (kernel-checked) / **CAND** (paper argument) / **TESTED** (exact
computation, evidence record given). Notation: N = 2n, E = 12m − 2n, E_F = 60F − 2n,
E_H = 120H − 2n (m, F, H = Lean's class counts `params n`, adjusted columns), γ(r) = constants
depending only on r = n mod 8.

## 1. What the Lean proof uses (Free6 @ 2307610 + LC's `Slide/Position.lean`)

| group | statements | nature |
|---|---|---|
| count input | `CountSpec` = Lemma C3: 6 inequalities `|60F − N|, |120H − N|, |12m − N| ≤ O(log N)` (LEAN for all n, `params_counts`) | count estimates vs N/60, N/120, N/12 |
| base | `PosBase`: 17 fields — n ≥ 4096; σ, τ closed forms; `tl ≥ 13`; **`tl ≤ 12 + N/8192`** (linearised log); C3 restated (6); p odd, p ≥ 63, 64p ≤ n, p² ≤ n < (p+2)², √n ≤ p + 1 | count / log / root estimates |
| derived (LC) | `lite` (10), `par`, `lin` (9), `honest_S/c/a`, `clean` (16 equations), P1 (`c ≥ 2p+3`, `c ≥ 2√n+1`, `n ≤ 16c`, `c ≥ 96`), P2, `pos_r4` (`|R4| ≥ 200`), P6, `square_mem_R1` | exact identities + margins |
| new (LF) | `pos_r23` (`+401` margin), `pos_room` (`+607`), `honest6`, `honest_r4`, `kappa6`, `apA_length_ge`, `recuts_le`, `bank_length`, **`bank_core`**, `pairs_enough`, `blocks_enough`, `bank_numeric` (3) | identities + one budget inequality |
| spec `Position6` | 9 fields: c_pos, F_lt_a, r23, room, r4, w, sq, pairs, blocks | see §2 |
| spec `BankSpec6` | K ≥ 2, \|κ\| ≤ 10K, 6n ≤ 10K + c\|κ\| | balance capacity |
| spec `Parity6` | 5 parity fields | parity, not capacity (never fails alone, `FAILURES.md`) |

By nature:

* **"a block fits below another" = a run has non-negative length** (7): c_pos (C-run ≠ ∅),
  F_lt_a (A-run beyond the fives), r23 (R23 below the window), room (window inside R23),
  r4 (R4 ≥ 0, the fives' b + 4 below N − 1 − 2θ), w (W holds the window domino), sq (hole in R1).
* **count estimates** (C3 + log + root): 6 + 2 + 6.
* **closure supply** (2): pairs (F + H pairs of difference 4), blocks (H AP blocks).
* **balance capacity** (3 + `bank_core`): K ≥ 2, κ ≤ 10K, 6n ≤ 10K + cκ.

## 2. Exact slack forms (TESTED: `scripts/slack.py`, 0 mismatches n ≤ 6000; γ table from n = 200..3000, `scripts/thresholds.py`)

Every linear position field is the length of a run, and equals exactly

| field | run | slack (exact) | asymptotic | binding when |
|---|---|---|---|---|
| c_pos | C-run | 2(c − 1) = n/6 − E/6 + γ_c(r), γ_c ∈ [−7, −3/2] | n/6 | never beyond n = 42 |
| F_lt_a | A-run after the fives | 2(a − F − 1) = n/10 + E/3 − E_F/30 + γ_a(r) | n/10 | E very negative |
| **r23** | R23 below the window | x0 − r23Start − 1 = **n/6 + 5E/6** + γ₂₃(r), γ₂₃ ∈ [−3/2, 11] | n/6 | **E < −n/5** |
| room | window inside R23 | implied by r4 for n ≥ 52 (CAND: room slack ≥ (5σ − N + 1)/2 − 13 > n/4 − 13) | n/2 | never beyond 33 |
| **r4** | R4 | N + 1 − 2θ − r4Start = **n/6 − 2E/3** + γ₄(r), γ₄ ∈ [−15, −7/2] (−15 for n ≡ 2 mod 8) | n/6 | **E > n/4** |
| w | W | c + h + ι − 2H − zv − 2 = n/20 − E/12 − E_H/60 + γ_w(r) | n/20 | never beyond 59 |
| **sq** | R1 ∋ p² | p² − r1Start = **p² − 5n/6 − E/6 − 5/2** | n/6 − (n − p²) | n − p² > (n − E)/6 − 5/2 |
| pairs | — | F + H ≤ \|pairs4\| + 2\|apA\| | n/6 − n/20 | never beyond 23 |
| blocks | — | recuts + H ≤ \|apA\| | ≈ n/24 | never beyond 53 |
| **budget** (`bank_core`, feeds pairs, blocks, bank) | AP blocks of R23 ∪ R4 | 10(⌊\|R23\|/4⌋ + ⌊\|R4\|/4⌋) − 4(c+h+ι) − 5(F+H) − 10H − 20 | **n/12** | the tightest linear inequality of the Lean proof |
| bank quadratic | — | 10K + 4c(c+h+ι) − 6n | n²/36 | n < 216 |

(r23 and r4 express m: **r23 ⇔ m ≳ 3N/40, r4 ⇔ m ≲ 3N/32**, i.e. the number of odd-height
columns must lie within ≈ N/120 below / N/96 above N/12.)

## 3. The consolidation

**(I) One free parameter, one invariant (TESTED; CAND proof is one line each).** The layout has
exactly one linear degree of freedom, the slide h (shift of the C-run's b′ block). Replacing
h by h + 2j (j ∈ ℤ) moves 2j triples from the slide run to the fold run (a ↦ a + 2j,
c ↦ c − 2j) and leaves **c + h, κ = 4(c + h + ι), |W|, the parities of all runs, and
Σ := slack(r23) + slack(r4)** unchanged (checked n = 200..3000, j ∈ {−3, −1, 0, 2}; 0 failures).
Σ = n/3 + E/6 + γ₂₃ + γ₄. Hence **r23 and r4 are one inequality, Σ ≥ 0, plus a choice of j**;
the Lean rule fixes j = 0 (h ∈ {0, 1}), and every r4/r23 failure of the Lean rules (22 values,
all ≤ 122) is a case where the window is non-empty but j = 0 lies outside it
(`scripts/slide_window.py`, `data/slide_window_3_1200.txt`).

**(II) The window of a.** With h free, the six linear fields (c_pos, F_lt_a, r23, room, r4, w)
say only: **a lies in a window ≈ [n/24, n/8]** (a = fold length; the Lean choice is a ≈ n/12,
in the middle). Exact feasible windows: n = 200: a ∈ [9, 23]; 500: [21, 61]; 1000: [43, 123]
(n/24 = 41, n/8 = 125). The window is non-empty for every n ≥ 60 (TESTED to 1200; empty only
for n ≤ 59 except 22, 36, 38, 39, 41, 44, 45, 47, 52, 54, 55, 57). The margins n/24 dwarf the
count errors |E| ≤ 4·log₂N + O(1).

**(III) The minimal transparent set.** All of `Position6` and `BankSpec6` follow from:

1. the exact identities (LEAN: `clean`, `honest6`): S = c + m + ε + h + ι, m = a + ι + c,
   κ = 4(c + h + ι), r23Start + 2|R23| = bLow, r4Start + 2|R4| + 2θ = N + 1;
2. **the a-window**: F + 1 ≤ a and the two ends of Σ (r23, r4) — with the Lean h, these are
   −n/5 ≲ E ≲ n/4;
3. **W ≥ 2H + 2** (w) — implied by r4 and H ≤ N/120 + O(log N) asymptotically (c ≳ n/16 > n/30);
4. **the square in its run** (sq) — the only non-linear one: n − p² ≤ n/6 − E/6 − 5/2;
5. **the AP-block budget** (`bank_core`) — slack n/12 − O(log n); gives pairs, blocks, K ≥ 2,
   κ ≤ 10K;
6. the quadratic bank inequality 6n ≤ 10K + cκ (needs only c ≥ 24, n ≤ 16c).

(room ⇐ r4 for n ≥ 52; c_pos ⇐ the a-window; pairs, blocks ⇐ 5.)

**(IV) The count input, intrinsically.** 12·m_raw = N − (N mod 8) + 12·b₂ + 8·Σ_{i≥3}(−1)^i b_i
(b_i the binary digits of N), equivalently **m(N) = m(⌊N/4⌋) + #{odd k ∈ (N/8, N/4]}**: removing
the two bottom rows of the board leaves the board of ⌊N/4⌋ (TESTED N ≤ 40000; F, H likewise as
alternating series of A_L = ⌊N/2^{L+1}⌋ + b_L, `scripts/counts.py`). So |E| ≤ 4·⌈log₂N⌉ + 12 +
(adjustments of the columns 1 and p) and E is an explicit digit sum, not just O(log N).
Observed ranges for N ≤ 40000: 12m − N ∈ [−50, 56], 60F − N ∈ [−138, 132], 120H − N ∈ [−270, 264].

## 4. Thresholds: conservative vs intrinsic vs exact

Last n at which the worst case violates each field (`scripts/thresholds.py`,
`data/thresholds.txt`; "C3" = Lean's count bounds with exact tl; "intrinsic" = the true range of
(E, E_F, E_H) over all n with the same bit length; "exact" = `data/classify_*.csv`):

| field | C3 | intrinsic | exact |
|---|---|---|---|
| r23 | 575 | 175 | 85 |
| F_lt_a | 463 | 151 | 61 |
| r4 | 418 | 178 | 122 |
| w | 357 | 127 | 59 |
| c_pos | 106 | 66 | 42 |
| sq (with n − p² ≤ 4p + 3) | 769 | 661 | 437 |
| budget (`bank_core`) | 1661 | — | (holds where the rules work) |
| BankSpec6 | — | — | 234 |

**LEAN (`d6/lean/LowPosition.lean`, checked against the audit-slide build, axioms ⊆ {propext,
Classical.choice, Quot.sound}, no sorry):**

* `linear_fields : ∀ n ≥ 664,` the six linear fields of `Position6` — from `params_counts`
  only, with `tl ≤ 10 + N/1024`;
* `position6_low : ∀ n ≥ 2048, Free6.PositionSpec6 n` and
  `bankspec6_low : ∀ n ≥ 2048, Free6.BankSpec6 n` (Lean had n ≥ 4096). The binding inequality
  at 2048 is the AP-block budget.

So the threshold 4096 halves with no new idea, and the specs are *true* from 438 on: the gap
438 → 2048 is the price of (a) the budget inequality `bank_core` (a sufficient condition that
merges three needs into one), (b) the square estimate n − p² ≤ 4p + 3, (c) O(log N) count
bounds. Not yet done (LEAN): `ParityObl6`, `CoverObl6`, `PackSpec`, `BoardSpec` are stated with
`n₀ = 4096` and use it only through base facts (`Facts.hn`, `Base.hn`, `pack_spec`,
`length_uncovered_slide`); re-proving them for n ≥ 2048 would turn the two theorems above into
`free6_solutions` for n ≥ 2048 and halve the certificate range.

## 5. The smallest precise statement that blocks a lower threshold

For the Lean rules (h ∈ {0, 1}, square in R1): **for n ≡ 1 (mod 4) the square field
r1Start ≤ p² is false at n = 437** (p = 19, p² = 361 < r1Start = 369; R1 = [369, 437], and
the next odd square 441 > n; `scripts/f6.py 437`), and it fails for 33 values in [41, 437]; R1 is an interval of width
≈ n/6 − E/6 below n while consecutive odd squares are 4p + 4 apart, so no argument about the
present rules can go below 437. Any uniform proof below 437 must change the square rule
(e.g. `sq23` in `CANDIDATE_STEERED.md`), and below 122 also the slide rule (`hk`).
