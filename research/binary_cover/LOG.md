# binary_cover — LOG (branch `exp/binary-cover`, agent X: exact-cover engine)

Check: `export PATH=$HOME/.elan/bin:$PATH; lake --dir /home/user/power-products env lean <ABS>/research/binary_cover/Cover.lean`
(prints `#print axioms` for every main theorem; all are `[propext, Classical.choice, Quot.sound]`).

## 2026-12-06 20:45 UTC — Parts 1–2 (generic criteria, pieces, O2)

- LEAN `Cover.lean`, `isPermOfRange_of_nodup_mem`: nodup + (`x ∈ xs ↔ 1 ≤ x ≤ m`) ⇒
  `isPermOfRange xs m = true`. Axioms: propext, Classical.choice, Quot.sound. Reuses
  `PowerProducts.isPermOfRange_iff` (master, `PowerProducts/Basic.lean`).
- LEAN `isPermOfRange_of_cover` / `valid_of_cover`: counting version (length ≤ m and every
  x ∈ [1, m] occurs; no nodup, no disjointness). Same axioms.
- LEAN `isPermOfRange_congr`, `isPermOfRange_of_perm`, `flattenPairs_perm_fst_snd`,
  `mem_flattenPairs_append`, `valid_of_bases_exps`. Same axioms.
- LEAN `Piece` (cells, P, mem, nodup), `Piece.union`, `Piece.congr`, `Piece.reorder`,
  `Piece.ofList`; `perm_of_pieces` (arbitrary nodup target), `isPermOfRange_of_pieces`,
  `valid_of_pieces`. Same axioms.
- LEAN `O2_exactCover_proof`: obligation O2 of `research/binary_final/Obligations.lean`
  (commit c5e6c24), statement copied verbatim. Same axioms.

## 2026-12-06 21:05 UTC — O1 and binary columns

- LEAN `Cover.lean`, `O1_baseEnum_proof : BinaryObligations.O1_baseEnum` (Defs `oddPart`, `isBase`,
  `expList`, `colKeys`, `colLen`, `O1_baseEnum` copied verbatim from binary_final c5e6c24).
  Axioms: propext, Classical.choice, Quot.sound.
- LEAN generic columns: `odd_mul_two_pow_inj`, `exists_odd_mul_two_pow`, `columnCells`,
  `mem_columnCells`, `nodup_columnCells`, `length_columnCells`, `Piece.columns`, `Piece.column`.
- LEAN `four_oddPart_le_iff`: for `x ≤ N`, `4·oddPart x ≤ N ↔ (x odd → 4x ≤ N) ∧ (x ≡ 2 mod 4 →
  2x ≤ N)` (the base set in `omega` form); helpers `oddPart_mul_two_pow`, `oddPart_spec`,
  `mem_colKeys`, `nodup_colKeys`, `lt_colLen`.

## 2026-12-06 21:15 UTC — exponent list in linear form

- LEAN `Cover.lean`, `mem_expList`: `x ∈ expList n j ↔ 1 ≤ x ∧ x ≤ 2n ∧ ((x%2=1 ∧ n < 2x) ∨
  (x%4=2 ∧ n < x) ∨ (n%4=2 ∧ x=1)) ∧ ¬(n%4=1 ∧ x=3j)`. Axioms: propext, Classical.choice, Quot.sound.
- LEAN `isBase_iff` (linear form of `isBase` for x ≤ 2n), `nodup_expList`,
  `perm_expList_of_pieces` (pairwise disjoint pieces covering the linear description ⇒
  `(allCells ps).Perm (expList n j)`). Same axioms.
