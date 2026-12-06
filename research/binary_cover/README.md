# binary_cover — exact-cover engine (`Cover.lean`, namespace `PowerProducts.Cover`)

Check: `lake --dir /home/user/power-products env lean <ABS>/research/binary_cover/Cover.lean`
(28 `#print axioms` lines, all within propext / Classical.choice / Quot.sound). Research files cannot
import each other: paste `Cover.lean` after `Obligations.lean` + `PartitionPart.lean` and delete its
two marked "Defs ... copied verbatim" sections (pinned to exp/binary-final a6b1c0e / 1fa1262).

How a construction agent uses it, in ten lines:
1. `O1_baseEnum_proof : O1_baseEnum` and `O2_exactCover_proof` discharge O1 and O2 as stated.
2. For the `cover` field use the counting route: `cover_of_surj` (LayoutOK) or
   `cover_of_surj_partition` (PartitionOK). Hypotheses: `2 ≤ n`, the `len` (+ `sizesMatch`) and
   `ghost` fields, and surjectivity only: every `x` with `1 ≤ x ≤ 2n`, (`x` odd ∧ `n < 2x`, or
   `x % 4 = 2` ∧ `n < x`, or `n % 4 = 2 ∧ x = 1`), `¬ (n % 4 = 1 ∧ x = j*j)` occurs in the layout.
3. Unfold the goal `x ∈ layoutExps n L` / `x ∈ partExps n P` with `mem_layoutExps` / `mem_partExps`.
4. Case-split `x` by its interval and residue (`omega` decides which family it is in) and exhibit
   the step: `mem_apCells_of`, `mem_familyCells_of j hj`, decoder `j := (x - x₀) / d`.
5. `mem_expList` is the linear description of the exponents; `length_expList`, `length_layoutExps`,
   `length_partExps` say each list has exactly `n` elements (so no nodup/disjointness is needed).
6. If you prefer exact pieces: `Piece.ap a d m` (P: `a ≤ x < a + d*m ∧ x % d = a % d`),
   `Piece.interval`, `Piece.family J f dec P` (decoder), `Piece.columns`, `Piece.union/congr/reorder`.
7. Then `perm_of_pieces` / `perm_expList_of_pieces` / `isPermOfRange_of_pieces` / `valid_of_pieces`.
8. Side conditions on a literal list of pieces: `pieces_omega` (or `pieces_omega [extra simp lemmas]`).
9. Interleaved affine families `[f₁ j, f₂ j, f₃ j]`: `familyCells_{cons,pair,triple}_perm` + `Piece.reorder`.
10. Templates: `toy_cover`, `toy_cover_counting`, `family_example`, `triple_example`, `length_of_baseLin`.
