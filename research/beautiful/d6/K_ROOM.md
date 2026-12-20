# D6 round 2b: the room of K's COINS + CRUMBS + CHANGE

Agent D, 2026-12-20. Target: `k6/CANDIDATE_COINS.md` §8 (blocking statement), builder
`k6/scripts/coins_fc.py` (copied to `scripts/`, with `coins.py`, `room_fc.py`). Status words
LEAN / CAND / TESTED.

## 1. Fields and exact slacks (TESTED: closed forms = fields, 0 mismatches n = 3..6000,
`scripts/k_fields.py check`)

Deviations e_T = 15T − N, e_F = 60F − N, e_H = 120H − N (columns k ≥ 3, column p from 2p),
dl = [T odd] (Δ = 2T + 2dl), D = N − p² ∈ [1, 4p+4) (d = −1 only), integer units:

| field | inequality | slack |
|---|---|---|
| I1 | 2a₀ + Δ + 4T + 4F − 4 ≤ 2τ | n/15 − 2e_T/5 − e_F/15 − 2dl + g1, g1 = 0, −1, −2, 1 (n mod 4) |
| I2 | a₀ + 2Δ + 2T + 8F − 2 ≤ N − 1 (< p² if d = −1) | 13n/30 − 2e_T/5 − 2e_F/15 − 4dl + g2 (− D), g2 = 0, −5/2, −1, −1/2 |
| I3 | 8H ≤ Δ | 2n/15 + 2e_T/15 − e_H/15 + 2dl |
| change | Δ + 20 ≤ 10K | ≈ 5·(I2 slack)/8 − Δ ≈ 0.27n (K ≥ coins of the top O-run) |
| offset | 45N ≤ T·Δ (≤ 10 crumbs, levels ≤ 9) | ≈ 0.036n² − 90n |
| crumbs | r ≤ 10 < t | t ≥ 11 iff n ≥ 1024; ≡ 0 mod 4 is the cell count (identity, not room) |

I2 is sufficient, not necessary: at n = 37, 57 p² falls in a free gap and the builder does not
need it. Least exact slack/N for 4096 ≤ n ≤ 16383: I1 0.0314 (= N/32, i.e. N/127 V-members),
I2 0.174, I3 0.064.

## 2. Thresholds (`data/k_thresholds.txt`): last n with negative worst-case slack

| field | C3 (`count_adjusted`, j = 2) | intrinsic (per bit length) | exact |
|---|---|---|---|
| I1 | 746 | 210 | 106 |
| I2 | 421 | 277 | 81 |
| I3 | 314 | 31 | 25 |

**The existing Lean count bounds suffice**: `Slide.count_adjusted` (classes 3, 1, 2 with j = 2)
gives |e_T| ≤ 15⌊(tl+2)/4⌋ + 45 etc.; I1 needs n ≳ 750 with exact tl, ≈ 825 with the
linearised log. No sharper count lemma is needed (TESTED: the j = 2 bounds hold for K's T, F, H
for every n ≤ 6000). The orchestrator's worry (slack N/127) is in V-members; in integers the
slack is N/30 against deviations O(log N).

## 3. LEAN: `lean/KRoom.lean` (5.8 s; axioms propext, Classical.choice, Quot.sound; no sorry)

Abstract `KParams` (n σ τ T F H p tl K) with `pl`, `a₀ = σ + 2pl`, `Δ = 2T + 2(T mod 2)`;
`KBase` = n ≥ 1024, σ/τ closed forms, 1024·tl ≤ 2n + 10240, C3 for T, F, H (count_adjusted shape,
j = 2). Proved:
* `k_room` (n ≥ 1024): I1, I2 (≤ N − 1), I3;
* `KSq` (+ pl = 1, p² < N < (p+2)², 32p ≤ n — true from n ≥ 2048): `k_room_sq`: I1, I2 below p²,
  I3, N < 4p²; `Q.change` (n ≥ 1536);
* `B.change`: Δ + 20 ≤ 10K given that the top O-run has ≤ 4K + 3 members;
* `B.offset` (n ≥ 3072): 45N ≤ T·Δ.

Realistic Lean n₀: 1024 (d ≠ −1), 2048 (d = −1, from the linear √ bound 32p ≤ n), 3072 if the
crude crumb torque bound 45N is used for `hE`. Certificate burden 3..3071 (vs 3..4095); with a
sharper crumb bound (alternating sides) or the √ bound `4p + 4 ≤ n/8` replaced by p² facts, 2048.

## 4. K's failures below 181 (49; `data/k_classify_3_400.csv`, first failing obligation)

* board 2 (3, 4): no column 1 / a column with < 3 cells.
* square 5 (5, 9, 13, 17, 25): column p too short or p² = σ — √N is not small against N/8.
* I1 9 (6, 10, 18, 26, 33, 34, 41, 42, 106): the triples'/fives' w pass 2τ — slack n/15 against
  2e_T/5 with e_T up to +25 at these sizes.
* I2 5 (21, 53, 73, 77, 81): p² lands inside the y/five/six runs (D ≈ 4p eats the 13n/30).
* notes 28 (7 … 78, 180): |R| needs more triples changing side than are on that side (K's I5);
  in Lean this is replaced by the frame's greedy/offset hypotheses.
