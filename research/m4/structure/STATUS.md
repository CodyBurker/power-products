# M4 structure — STATUS (branch m4/structure)

_Updated 2026-12-06._

## Best results
- **Best experimental threshold: n ≥ 610 for design W0** (`construct_w.py`: M3 bases + gap
  squares + exact twins on non-AB pairs + natural absorber, no designed region). Verified with
  scripts/verify.py for every n in [610, 4834+] (no failure ≥ 610 so far) (`data/w0_100_10000.log`; END is the last line of
  the log; sweep to 10000 was running when this was written). M3's prototype floor was 5970.
- **Best mathematically justified threshold: unchanged (M3, 8462).** W1 skeleton in Lean
  (`lean/W1Interfaces.lean`: `w1_of_parts`, `xSpecW_of` PROVEN); open nodes LayoutW, ReshapeSpec,
  NumW, ZSpecW(quads). W1 hypotheses checked on real data for every n in [3198, 4600]
  (`w1_check.py`): phase-1 target n₁ = 3830 (3198 with greedy X).

## Binding constraints
- Provable: (T) twin supply with the worst-case twinless bound (≈ 8.7√A against the true
  ≈ 1.07√A); below n ≈ 3900 also (Tg) (X target table 93 vs Φ(A/18)); below n ≈ 6000 the room
  for the designed region (patch 108 + X blocks 200 + ladder).
- Structural (true counts): (T) with the true twinless count gives n ≈ 600, W0's floor.

## W1 proof plan
- `w0_proof.md`: reuse ZSpec; interfaces I1–I4; with zero-sum quads phase 1 n₁ ≈ 3400–3900.

## Next steps
1. Finish the W0 sweep to 10000 and record any failure.
2. Greedy X-sign lemma (cheap): (Tg) bound 93 → 44.
3. "Twins by construction" exponent partition, for a threshold near 1000 (not started).

## Rejected approaches
- NT (near twins on AB pairs): empty directions; no effect on (T).
- All-AB tiling: density 2.108 < 2.19 needed.
- Near twins on non-AB pairs: residuals unbounded in d5/d7 in the worst case.
- Regional twinless bound: no gain at A ~ 10⁴.

## Update 2026-12-06 (Lean)
- Layout node I4 CLOSED (room 210, n ≥ 3198): `lean/W1Closed.lean` (`layoutW_3198`, `w1_3198`).
- Fill CLOSED on the phase-1a route (blocks in the top interval, room 412): `xSpecW_ofF`.
- `ladSpec_of` (LadPick + TwinCount ⇒ LadSpec), `w1_of_partsL`, `numW_of`, `numW_const` PROVEN.
- Open: LadPick (H3), TwinCount + ZSpecW for quads (Stage-1), LayoutW with room 412 (layout agent).
- Provable threshold still 8462 until those close; phase-1a target n ≈ 5300, phase 1 (Fill below A) 3198.
- H1 negative (w0/twins): nothing provable below ≈ 2700–3500. Phase 1 (n ≈ 3198–3400) is the
  realistic provable target; phase 2 is dropped unless a new idea appears.

## Handover state (keep current) — 2026-12-06 late
PROVEN (lean/, build with lean/mk.sh; W1Interfaces.lean alone compiles with `lake env lean`):
- `w1_5214` / `w1_5214_m3table` (W1Closed.lean): n ≥ 5214 from LadPick (H3), TwinCount, NumW, ZSpecW.
- `layoutW_5214`, `layoutW_3198` (pinned LayoutW1.lean, w0/layout c86f46d).
- XSpecW now also gets `hi ≤ 2|E| + 26` (derived in w1_of_specs); LadSpec also gets that and
  `4|SQ ++ SQW| + 204 = |E|`.
IN PROGRESS (W1Interfaces.lean, end of file): `r1_twin`, `TwinCountQ`, `prem_closed` (premise
`twinlessNB Rest + 91 ≤ |Rest|` in closed form for all A ≥ 10010, needs |Lad| ≤ 95).
NEXT: `ladSpecQ_of : LadPick (ℓ ≤ 95) → TwinCountQ → LadSpec` (twinlessNB Rest ≤ twin_bound Σk + 3 +
15 (windows) + r1_twin m, via filter-subset of oddKeys); then `w1_5214Q` in W1Closed with Stage-1's
`M4ZQ.lemmaZ_q_m3 : ZSpecW twQ 221 105 93` (m4/lean a1fa62b, bridge by Iff.rfl) and their TwinCountQ
(TB ≈ 484 at 10010; with ℓ ≤ 95: TB + ℓ ≤ 721 OK). Remaining open after that: LadPick (H3).
Second priority: Fill for the 210 route (plan in w0_proof.md §12).
