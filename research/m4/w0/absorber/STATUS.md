# STATUS — W0 absorber / pool-form ladder (helper H3, branch w0/absorber)

Top priority: the pool-form ladder lemma (LadPick from a pool `P` of gap-1 pairs), A0 = 10010 first.

## PROVEN (Lean scratch, compile with `bash lean/mk.sh [File.lean]`; no sorry)
- `lean/FloatLadder.lean`: `FL.fl_stage` (one floating-ladder stage, completeness + sum growth `flg`).
- `lean/RunTable.lean`: `FLD.two_runs` (two disjoint 3-runs of `good` numbers in every 127-window;
  kernel-checked table mod 2520).
- `lean/PoolLadder.lean`: bookkeeping lemmas (`mkSq_good`, `chunk2` re-matching, `ends_zip`,
  `complete_prepend`, `flatMap_mkSq`).

## IN PROGRESS
- `lean/PoolLadder.lean` main theorem `pool_ladder`: nest seed (22 starts p0+2i, 11 squares, sum 167
  incl. the 1) + one `fl_stage` + padding `npad` re-matched pairs; R1 = consecutive re-matching of
  the rest. See notes.md §6 for the design.

## OPEN
- Numeric instantiation for A in [10010, ...): `hi ≤ flg 127 Tcap |U| 167 + lo` with
  Xlo = (A+1)/2 + 254, Tcap = c + 130 - Xlo - |U|*128 (|U| = 12 suffices up to A = 16122; the
  number of rungs grows like log2(A/84) + 3 beyond).
- Density bridges: (Erun) good-runs ⇒ gap-1 pairs of P in (A/2, A]; (Etop) seed stretch and uppers
  in the top run. The LadPick statement with only GSet is FALSE (notes.md §6).

## Next step
Finish `pool_ladder` in `lean/PoolLadder.lean`, then the numeric instantiation lemma.
