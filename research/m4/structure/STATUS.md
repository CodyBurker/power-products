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

## Handover state (keep current) — 2026-12-06, W1 CLOSED: n ≥ 5398
**PROVEN: `PowerProducts.W1.power_products_ge_5398 : ∀ n, 5398 ≤ n → Nonempty (Solution n)`**
(`lean/W1Final.lean`; build `lean/mk.sh W1Final.lean`; standard axioms only, no sorry/native_decide).
- 5398 ≤ n < 6698: `w1_of_partsLUU` (lean/W1U.lean: W1 with `A ≤ A₁` threaded, room 457, `ERuns`
  and `E ⊇ (A,hi]\{Atop}` passed to the ladder) with
  - `W1L.layoutW_5398 : LayoutW 5398 10332 457` (pinned lean/LayoutW1.lean, w0/layout f31bc5e);
  - `ladPickU_33 : LadPickU 10332 12821 (fun _ => 33)` (lean/LadW1.lean) from H3's `PL.pool_ladder_A9`
    (pinned PoolLadder/FloatLadder, w0/absorber 53a0bab) and `ER.density_of_runs`/`run_nb`/`nb_classify`
    (pinned ERun/RunTable); `ERuns` comes from `ER.run_in_window` + `ER.del_sparse` (SWBlock);
  - Stage 1's `M4W.twinCountQ` (pinned TwinW1, m4/lean 876be0c) and `M4ZQ.lemmaZ_q_m3`;
  - `numWU_q`, `A_le_of_count` (W1Closed.lean).
- n ≥ 6698: `power_products_ge_6698` (PowerProducts.M4, on master).
File list for integration (all in research/m4/structure/lean/, module order as in mk.sh):
LayoutW1, W1Interfaces, TwinW1, RunTable, ERun, W1U, FloatLadder, PoolLadder, LadW1, W1Closed, W1Final
(CellsP and TopSeed are not needed by W1Final).
NEXT (optional): room 446 via a seed below Atop when Atop ≥ A + 90; Fill for the 210 route (n ≥ 3198).
