# STATUS — W0 absorber / pool-form ladder (helper H3, branch w0/absorber)

Top priority: the pool-form ladder lemma (LadPick from a pool `P` of gap-1 pairs), A0 = 10010 first.

## PROVEN (Lean scratch, compile with `bash lean/mk.sh [File.lean]`; no sorry)
- `lean/FloatLadder.lean`: `FL.fl_stage` (one floating-ladder stage, completeness + sum growth `flg`).
- `lean/RunTable.lean`: `FLD.two_runs` (two disjoint 3-runs of `good` numbers in every 127-window;
  kernel-checked table mod 2520).
- `lean/PoolLadder.lean`: **`PL.pool_ladder` PROVEN** (axioms propext, Classical.choice, Quot.sound):
  pool `P` (pair starts, `a + 2 ≤ b`, even length, cells in [lo, hi]) + seed stretch `p0 + 2i ∈ P`
  (i < 22, p0 > c) + uppers `U ⊆ P` in [c+2, c+H] (H + δ ≤ 169) + density `(X − δ, X]` for
  Xlo ≤ X ≤ c + room `Xlo + |U|(δ+1) + Tcap ≤ c + δ + 3` + `hi ≤ flg δ Tcap |U| 167 + lo` +
  `22 + 2|U| + 2 npad ≤ |P|`  ⇒  Lad, R1 cutting exactly `cells P`, all `SqN`, p = 1, R1 hulls
  ordered, |Lad| = 11 + |U| + npad, `1 :: Q` complete (perm), `flg ≤ ΣQ + 1`.

## IN PROGRESS
- Numeric instantiation (δ = 127, c = A, |U| = 12) for A ≥ 10010.

## OPEN
- Numeric instantiation for A in [10010, ...): `hi ≤ flg 127 Tcap |U| 167 + lo` with
  Xlo = (A+1)/2 + 254, Tcap = c + 130 - Xlo - |U|*128 (|U| = 12 suffices up to A = 16122; the
  number of rungs grows like log2(A/84) + 3 beyond).
- Density bridges: (Erun) good-runs ⇒ gap-1 pairs of P in (A/2, A]; (Etop) seed stretch and uppers
  in the top run. The LadPick statement with only GSet is FALSE (notes.md §6).

## Next step
Numeric instantiation lemma (flg bound for A ≥ 10010), then the density bridges.
