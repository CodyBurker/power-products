# Agent LN (Lean frame) — log

## 2026-12-20
- Branch `exp/beauty-ln` from master 6becda0.
- `TileFrame.lean` (LEAN, self-contained: imports only `PowerProducts.Basic` + Mathlib.Tactic):
  `Tile`, `Piece` (copy of Compose's `Item2`), `Tiling n`, `Tiling.toSolution`,
  `solution_of_tiling`. Compiles with `lake env lean` (~5 s). Design: one `perm` hypothesis over
  cells ++ exponents of tiles and pieces; special classes are `Piece`s (`loose`, `square`).
- Sanity instance found by `search` (s2.py, scratch): N = 32, z = 18 on cell 1; column 1 levels
  1..5 five {9,19,21 ‖ 22,27}, column 3 quad (29−,23+,25−,31+), column 5 (11+,26−,15+),
  column 7 (13−,17−,30+); D = −113 + 66 + 4 + 43 = 0.
