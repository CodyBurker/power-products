# M4 structure — STATUS (branch m4/structure)

_Updated 2026-12-06._

## Best results so far
- **Design W0** (`construct_w.py`): M3 bases (Lean `layout`) + gap squares + exact twins on
  non-AB pairs + *natural* absorber (no ladder, no filler, no patch). Verified solutions
  (scripts/verify.py) at n = 1000, 2000, 5000, 8000 at first try. Sweeps pending.
- Best experimental threshold: pending sweep. Best mathematically justified threshold: none
  new yet (M3: 8462).

## Binding constraints (current understanding)
- M3's floor ≈ 5970 is an artefact of its worst-case absorber (ladder for NEED = hi − A/6 placed
  in the top interval, length ≈ 800 > hi − A). The natural AB multiset is complete with sums
  ≫ targets already at n = 1000 (e1 sum 2426 vs max coefficient 490, targets ≤ 30).

## Next steps
1. Sweep W0 over n = 100..10000; record failures and their cause.
2. Identify what a proof needs (completeness lemma for the natural multiset).
3. Cube-construction repair → lemma question.

## Rejected approaches
- NT (near-twin pairs on AB pairs): AB pairs then carry mostly zero coefficients (too many exact
  twins), so directions are empty; superseded by W0.
