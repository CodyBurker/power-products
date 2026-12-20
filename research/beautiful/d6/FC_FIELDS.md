# D6 round 2a: the position fields of C's FREE COLUMN (stopped on retarget to K's coins design)

Status words LEAN / CAND / TESTED. Scripts in `scripts/`, data in `data/`.

## Fields (exact; TESTED: they decide `build_fc.build` up to the bank, 0 mismatches n = 3..8000,
`scripts/fc_fields.py classify`, `data/fc_classify_3_8000.csv`)

Layout: O: s-run [σ, σ+2a−2] | s′ | R1 | b′ [τ+2, τ+2c] | R23 | fold b from bLow = 3σ+2a−2 | fives'
b+4 up to 3σ+4a | R4. c = |S| − m − 2pl, a = m − c, pl = [n ≡ 1 mod 4].

| field | inequality | exact slack (E = 12m−2n, E_F = 60F−2n, E_H = 120H−2n, D = 3n/2 − p²) |
|---|---|---|
| c_pos | c ≥ 1 | n/12 − E/12 + γc |
| a_F | a ≥ F + 1 | n/20 + E/6 − E_F/60 + γa |
| r23 | τ + 2c + 4 ≤ 3σ + 2a | n/2 + E/2 + γ23 |
| r4 | 3σ + 4a + 1 ≤ N | n/6 − 2E/3 + γ4 |
| w6 | 2H ≤ c + pl | ≈ n/40 − E/24 − E_H/120 |
| six (pl=0) | τ + 2c + 4 + 8H ≤ 3σ + 2a | 11n/30 + E/2 − E_H/15 + γ23 |
| sq_lo (pl=1) | τ + 2c + 2 ≤ p² | n/3 + E/6 − D + 1/2 |
| sq_hi (pl=1) | p² + 8H + 4 ≤ 3σ + 2a | n/30 + E/3 − E_H/15 + D |
| bank | K ≥ 2, greedy/offset | builder only |

γ by n mod 4 (0,1,2,3): γc = −1, −9/4, −3/2, −3/4; γa = −1, 1/4, −1/2, −5/4; γ23 = 0, 5/2, 5, −1/2;
γ4 = −4, −15/2, −9, −9/2. Closed forms checked exactly, 0 mismatches n ≤ 3000 (`fc_slack.py check`).
No free parameter: a = 2m − |S| + 2pl ≈ n/12 sits inside the old window (a_F needs a > n/30, r4
needs a < n/8).

## Failures n < 150 (55), first failing field
cols 5 (3,4,5,9,17: tiny boards); c_pos 4 (6,10,13,25); a_F 10 (≤ 52); r4 18 (≤ 106: E large,
the fives' tops pass N); bank 9 (19–40: < 2 coins); sq_free 7 (49,73,77,105,109,145,149: D ≈ 4p
exceeds n/3, p² falls into the slide run); six 2 (81, 113: D = 1/2, no room above p² for the sixes).

## Thresholds (`data/fc_thresholds.txt`): last n with negative worst-case slack
C3 / intrinsic / exact: a_F 423/171/52; c_pos 85/37/25; r23 83/–/–; r4 338/130/106; six 196/31/–;
w6 306/82/–; sq_lo 309/257/149; **sq_hi 2157/581/113** (binding).

## LEAN: `lean/FCPosition.lean` (6.5 s; axioms propext, Classical.choice, Quot.sound)
Abstract `FCParams` + `FCBase` (n ≥ 512, σ/τ forms, 1024·tl ≤ 2n + 10240, C3 with j = 2): `fc_position`
(honest c, a; c_pos, a_F, r23, r4, w6, six). `FCSq` (n ≥ 2688, pl = 1, 2p² ≤ 3n < 2(p+2)², 32p ≤ n,
8192·tl ≤ 2n + 98304): `fc_square` (sq_lo, sq_hi, N < 4p²). FCBase's hypotheses hold for the real
parameters, TESTED n = 512..20000.
