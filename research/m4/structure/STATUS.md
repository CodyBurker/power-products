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

## Handover state (keep current) — 2026-12-06, after w1_5214_closed
PROVEN (lean/, build with lean/mk.sh: compiles LayoutW1, W1Interfaces, TwinW1 to scratch oleans,
then checks W1Closed; 0 errors, 0 warnings, standard axioms only):
- **`w1_5214_closed (ℓ) (hℓ : ℓ ≤ 95) (hP : LadPick 10010 (fun _ => ℓ)) : ∀ n ≥ 5214, Nonempty (Solution n)`**
  (W1Closed.lean). n ≥ 6698 comes from `power_products_ge_6698` (PowerProducts.M4). 5214 ≤ n < 6698 uses
  `w1_of_partsLU` with `layoutW_5214`, Stage 1's `M4W.twinCountQ` (pinned TwinW1.lean, m4/lean 876be0c),
  `M4ZQ.lemmaZ_q_m3`, `numWU_q` (TBq ≤ 523 on A ≤ 12821 via `TBq_le`, `sidK_le`, `kTab`), and
  `A_le_of_count` (n < 6698 ⇒ A ≤ 12821, via gcF 12822 = 1679).
- **The only open hypothesis is `LadPick 10010 (fun _ => ℓ)` with ℓ ≤ 95** (H3's pool ladder gives |Lad| = 33).
OPEN / NEXT:
1. LadPick: H3 says LadPick from GSet alone is FALSE. It needs (Erun) (H3, in progress) and (Etop)
   (layout agent: `W1L.top_seed_of_EFacts`, w0/layout aec7ba0). Plan: re-cut the seed and uppers out of
   P = SQ.filter (p = 1). Bridge needed: every E-cell of (A, B] outside the Atop gap-2 pair and the ≤ 1
   leftover gap-1 LP pair lies in cells(P). Then add (Erun)/(Etop) to LadPick (or derive them from EFacts).
2. Fill for the 210 route (w0_proof.md §12, fill_runs.py).
- PROVEN `lean/CellsP.lean` (standalone, `lake env lean`): `cell_in_P_of_GSet`: a cell c with A+1 < c,
  c+1 ≤ B, c−1, c, c+1 ≠ Atop, not in a gap-1 LP pair, lies in cells(SQ.filter (p = 1)). This is the
  re-cut bridge for H3's seed/uppers. Asked the layout agent (via coordinator) for p0 ≥ A+102 and
  uppers avoiding Atop's neighbours and a given gap-1 LP pair (capacity 17 ≥ 5 + m for m = 9).
