# STATUS — W0 absorber / pool-form ladder (helper H3, branch w0/absorber)

Top priority: the pool-form ladder lemma (LadPick from a pool `P` of gap-1 pairs), A0 = 10010 first.

## PROVEN (Lean scratch, `bash research/m4/w0/absorber/lean/mk.sh [File.lean]`; no sorry;
## axioms only propext, Classical.choice, Quot.sound)
- `lean/FloatLadder.lean`: `FL.fl_stage` (one floating-ladder stage; completeness + growth `flg`).
- `lean/RunTable.lean`: `FLD.two_runs` (two disjoint 3-runs of `good` numbers in every 127-window,
  kernel-checked table mod 2520).
- `lean/PoolLadder.lean` (namespace `PowerProducts.PL`):
  * `pool_ladder_gen`: abstract seed `SP` with `acc ~ 1 :: Q(SP)` complete, then one FL stage, then
    `npad` padding squares; `R1` = consecutive re-matching of the rest.  Output: `Lad`, `R1` with
    `((Lad ++ R1).flatMap sqList).Perm (cells P)`, all `SqN` with `q.2.1 = q.1 + 1`, `R1` hulls
    ordered (`s.2.2.2 < t.1`), `|Lad| = |SP| + |U| + npad`, `∃ C ~ 1 :: Lad.map sqQ, Complete C`,
    `flg δ Tcap |U| acc.sum ≤ ΣQ + 1`.
  * `pool_ladder_nest m` (nest seed on `2m+4` starts `p0 + 2i`, `m+2` squares, sum `2m²+5`);
    finite facts `nest9_E/A`, `nest11_E/A` by `decide`. `pool_ladder` = m = 9 version.
  * `flg_add`, `flg_lin`, `flg_dbl`, `flg_big'`: `T ≤ 2^m (S0 − 125)` ⇒ `125 + 6T ≤ flg 127 T (5+m) S0`.
  * **`pool_ladder_A`** (the deliverable): for `A ≤ 244·2^m`, `768m + 4600 ≤ A`, `hi ≤ 2A + 26`,
    pool `P` (pairwise `a + 2 ≤ b`, even length, cells in `[⌈A/6⌉, hi]`), seed `p0 + 2i ∈ P`
    (i < 26, `p0 > A`), `5 + m` uppers in `[A+2, A+122]` (∉ seed), density
    `∀ X ∈ [⌊(A+1)/2⌋ + 254, A], ∃ y ∈ P, X − 127 < y ≤ X`, `36 + 2m + 2npad ≤ |P|`
    ⇒ Lad/R1 as above with `|Lad| = 18 + m + npad`, `310 ≤ ΣQ`, `hi ≤ ΣQ + 1 + (A+5)/6`.
  * `pool_ladder_A9`: same with the m = 9 nest (22 starts = 44 cells), uppers in `[A+2, A+42]`,
    `A ≤ 84·2^m`, `|Lad| = 16 + m + npad` (valid while 5 + m ≤ 20, i.e. A ≤ 84·2^15); fits a
    100-wide top run with one hole better than the 52-cell m = 11 seed.
  * `exists_m`: every `A ≥ 10010` has such an `m` with `m + 6 ≤ log₂ A`.
  ⇒ `LB A = max 33 (12 + log₂ A)`; 33 for A < 2^21; 69 at A = 2^57.

- `lean/ERun.lean` (namespace `PowerProducts.ER`): **`erun` PROVEN** — for
  `G : XP.GSet (expList A N j Del Add) L A hi Atop kh B SQ LP`, `A ≤ B`, `Del` sparse
  (`∀ a b ∈ Del, a < b → a + 128 ≤ b`): `∀ X, (A+1)/2 + 254 ≤ X → X ≤ A → ∃ y,
  (∃ s ∈ SQ, qgap s = 1 ∧ (s.1 = y ∨ s.2.2.1 = y)) ∧ y ≤ X ∧ X < y + 127` (= `hD` of
  `pool_ladder_A9` for the pool of gap-1 square pair starts). Pieces: `good_mem_expList`,
  `run_in_window`, `run_nb`, `nb_classify` (gap-1 NbPair ⇒ gap-1 square pair or leftover `(y,1)`),
  `density_of_runs` (the leftover is below every gap-1 square; a lower 3-run exists).

## OPEN (for the lead / next agent)
- `del_sparse`: SWBlock ⇒ Del sparse (Del = k·{1,2,3,6} or k·{4,5,8,10}, k = swapK > A/10).
- Deriving the pool hypotheses from the layout (density bridges):
  (Erun) `∀ X ∈ [⌊(A+1)/2⌋+254, A]`, a gap-1 pair start of `P` in `(X−127, X]` — table part PROVEN
  (`FLD.two_runs`), bridge good x ⇒ x ∈ expList and Del sparsity OPEN;
  (Etop) 26-start hole-free seed stretch above A and `5+m` uppers in `[A+2, A+122]`: needs
  `(A, A+122+52+…] \ {Atop}` ⊂ E with the gap-1 NbPair parity (top run).  The LadPick statement
  with only `GSet` is FALSE (counterexample in notes.md §6).
- Seed placement for the exact 412 / 210 rooms: seed + uppers need ≈ 122 + 52 integers of hole-free
  top run above A (notes.md §6 room discussion).

## Next step
Density bridges (Erun) / (Etop) in Lean, or hand `pool_ladder_A` to the lead for LadPick.
