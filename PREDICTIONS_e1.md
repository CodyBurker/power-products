# Phase 1 — independent predictions (E1), agent pp-indep/verify-e1

Derived from the statement and `spec/` only; code in `code/`, raw output in `outputs/`.
(A second agent shares this worktree and wrote `PREDICTIONS.md`; this file is this agent's
phase-1 record and is intentionally separate.)

## P1 — per-period count
For even D in 2..208 the formula `∏_{p∈{3,5,7}}(p−1−[p∤D])` is **exact** (0 mismatches / 104
values).  For odd D the true count is **0** for all 105 values (r odd ⇒ r+D even), while the
formula gives 15–48: the statement must assume D even.  Minimum over even D = **15**, attained
by the 48 even D coprime to 105 (smallest **D = 2**); D divisible by 3/5/7 gives 30/20/18.
`15·⌊(M−α−D)/210⌋` is a valid lower bound for arbitrary α (brute check, 0 violations, slack 0
attainable) — no off-by-one.

## P2 — `12i`
`|blocked| ≤ 3·2i = 6i` and each blocked cell kills ≤ 2 candidates, so kills ≤ 12i.  This is a
strict upper bound: kills ≤ 2|blocked| ≤ 12i and double counting only reduces the distinct
kill set.  Simulation (A = 2·10⁵, 500 pairs): kills/12i ≤ 0.586, max kills per blocked cell = 2,
used-only blocking would give 4i.  Prediction: safe over-count, no under-count.

## P3 — threshold
Independent class-scheme count reproduces the measured |S| (260 at n=6000, 928 at n=2·10⁵ vs
stated 260–935).  Crossing of `15⌊(A−α−D)/210⌋ > 12i`:
i = all singleton pairs, D = max actual difference → **25,772** (step-29 grid 25,748);
per-pair D → 24,929; i = even pairs only → 11,013–15,367; D = 0.21A → 36,921.
Prediction: ≈2.57·10⁴ is right under the "singleton pairs (by parity)" reading, otherwise the
true threshold is ~1.1–1.5·10⁴.

## P4 — ratio
`12i/(15·periods)` = 0.9989 at the tightest surviving point (n = 25,605), ~1.0–1.02 at
n = 25,740; decays like 1/n above (0.86 at 3·10⁴, 0.59 at 6·10⁴).  With kills factor 6 instead
of 12 the threshold falls to 9,653.
