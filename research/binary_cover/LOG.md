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

## 2026-12-06 21:50 UTC — interface v2, counting reduction of `cover`, AP/family pieces

Defs now copied from binary_final a6b1c0e (interface v2: extra base `j·j`, `Layout` =
{groups, junk, j, e}). All statements below: LEAN, `Cover.lean`, axioms propext,
Classical.choice, Quot.sound.

- `mem_expList` (v2): last conjunct `¬ (n % 4 = 1 ∧ x = j * j)`; `isBase_iff`,
  `perm_expList_of_pieces` likewise.
- `length_of_baseLin`, `length_baseList` (R1 in Lean: the plain bases number
  `(n/2+1)/2 + (n+2)/4 + n/2 = n + δ`), `length_expList : 2 ≤ n → (n % 4 = 1 → (j*j) % 2 = 1 ∧
  n < 2*(j*j) ∧ j*j ≤ 2*n) → (expList n j).length = n`. Proof = three AP pieces + a point,
  side conditions by `pieces_omega`.
- `sum_colLen` (Σ colLen over colKeys + colLen n 1 = number of plain bases, from O1),
  `length_layoutExps : 2 ≤ n → len → ghost → (layoutExps n L).length = n`.
- `cover_of_surj : 2 ≤ n → len → ghost → (∀ x, 1 ≤ x → x ≤ 2n → (x odd ∧ n < 2x ∨ x%4=2 ∧ n < x ∨
  n%4=2 ∧ x=1) → ¬(n%4=1 ∧ x = L.j*L.j) → x ∈ layoutExps n L) → (layoutExps n L).Perm (expList n L.j)`.
  So the `cover` field needs surjectivity only: no nodup and no disjointness of the families.
- Pieces: `apCells`, `mem_apCells`, `nodup_apCells`, `length_apCells`, `Piece.ap`,
  `Piece.interval`; `familyCells`, `mem_familyCells`, `nodup_familyCells` (decoder),
  `length_familyCells`, `Piece.family`; `familyCells_cons_perm`, `familyCells_pair_perm`,
  `familyCells_triple_perm` (interleaved affine functions = union of APs); tactic `pieces_omega`.
- Examples: `toy_cover`, `toy_cover_counting` (1..2n = odd ∪ 2 mod 4 ∪ 0 mod 4, both routes),
  `family_example` (blocks of four with decoder), `triple_example` ({u, 2u, 3u}, needs J ≤ a:
  without it the triples overlap, e.g. a = 1, J = 5 gives 3 twice).

## 2026-12-06 22:15 UTC — PartitionOK form, membership unfolding, README

All LEAN in `Cover.lean`, axioms within propext / Classical.choice / Quot.sound (28 `#print axioms` lines).
- Defs `Partition`, `Partition.frame`, `partExps` copied verbatim from binary_final 1fa1262
  (`PartitionPart.lean`).
- `column_demand_count` (Σ column demands + junk + gadget exponents = n), `length_partExps`,
  `cover_of_surj_partition : 2 ≤ n → len → sizesMatch → ghost → (surjectivity in linear form) →
  (partExps n P).Perm (expList n P.j)`.
- `mem_partExps`, `mem_layoutExps` (membership unfolded to "some group / junk / gadget"),
  `mem_apCells_of`, `mem_familyCells_of` (surjective halves).
- README.md written.

## RESUME (paused 22:15 UTC on the owner's quota; resume after 01:10 UTC)

State: everything in `Cover.lean` compiles and is pushed. Items 1–5 of the brief, O1, O2,
`cover_of_surj` (LayoutOK, v2) and `cover_of_surj_partition` (PartitionOK, 1fa1262) are LEAN.
Next steps, in order:
1. `git fetch origin exp/binary-final exp/binary-pieces`; if A changed `Obligations.lean` or
   `PartitionPart.lean` after a6b1c0e / 1fa1262, re-copy the two Defs sections and recompile.
2. Check that pasting `Cover.lean` (minus its Defs sections) after A's `Compose.lean` compiles;
   name clash to watch: A has `colKeys_nodup`, this file has `nodup_colKeys`.
3. Coordinate with P (exp/binary-pieces, `Families.lean`): surjective-direction lemmas per
   family for the `surj` hypothesis of `cover_of_surj_partition`.
