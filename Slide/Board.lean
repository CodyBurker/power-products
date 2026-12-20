import Slide.Pack

/-!
# `BoardObl`: the board count `hcount` (agent LN, round 6)

The uncovered cells are: the cell `1` (column 1 starts at level 1), the cell `p` when
`n ≡ 1 (mod 4)` (column `p` starts at level 1), and the top cell `2^t` of column 1 when
`n ≡ 6 (mod 8)`: `u = 1 + [n ≡ 1 mod 4] + [n ≡ 6 mod 8]` (`length_uncovered_slide`).
The piece pairs: `P = [n ≢ 2 mod 8] + 2·[n ≡ 1 mod 4]` (`npairs_slide`). With `card_bases_mod4`
and `hcount_iff` (`#bases + P = u + n`) every class closes by `omega`.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

theorem sum_ite_eq (a x : ℕ) : ∀ l : List ℕ,
    (l.map fun k => if k = a then x else 0).sum = l.count a * x
  | [] => by simp
  | k :: l => by
    rw [List.map_cons, List.sum_cons, sum_ite_eq a x l, List.count_cons]
    by_cases h : k = a
    · subst h; simp; ring
    · simp [h]

theorem sum_ite_mem {l : List ℕ} (hnd : l.Nodup) {a : ℕ} (ha : a ∈ l) (x : ℕ) :
    (l.map fun k => if k = a then x else 0).sum = x := by
  rw [sum_ite_eq, List.count_eq_one_of_mem hnd ha, one_mul]

theorem nodup_oddCols (N : ℕ) : (oddCols N).Nodup := List.Nodup.filter _ List.nodup_range'

/-- the number of uncovered cells -/
theorem length_uncovered_slide {n : ℕ} (hn : n₀ ≤ n) :
    (uncoveredU (2 * n) (start n) (use n)).length =
      1 + (if n % 4 = 1 then 1 else 0) + (if n % 8 = 6 then 1 else 0) := by
  have hpack := pack_spec n hn
  unfold n₀ at hn
  have hp63 := sqp_ge hn
  have hp1 : sqp n ≠ 1 := by omega
  have hpodd := (sqp_spec n (by omega)).1
  have hpmem : sqp n ∈ oddCols (2 * n) := mem_oddCols.2 ⟨hpodd, by have := eight_sqp_le hn; omega⟩
  have h1mem : (1 : ℕ) ∈ oddCols (2 * n) := mem_oddCols.2 ⟨rfl, by omega⟩
  rw [length_uncoveredU]
  have e : ∀ k ∈ oddCols (2 * n), start n k + (height (2 * n) k - start n k - use n k) =
      (if k = 1 then 1 + (if n % 8 = 6 then 1 else 0) else 0) +
        (if k = sqp n then (if n % 4 = 1 then 1 else 0) else 0) := by
    intro k hk
    have := (hpack k hk).1
    unfold use start at this ⊢
    split_ifs at this ⊢ <;> omega
  rw [List.map_congr_left e, List.sum_map_add, sum_ite_mem (nodup_oddCols _) h1mem,
    sum_ite_mem (nodup_oddCols _) hpmem]
  omega

/-- the number of piece pairs -/
theorem npairs_slide (n : ℕ) :
    npairs (params n).pieces = (if n % 8 = 2 then 0 else 1) + (if n % 4 = 1 then 2 else 0) := by
  have hε : (params n).ε = if n % 4 = 1 then 1 else 0 := rfl
  unfold Params.pieces
  rw [hε]
  have e : (params n).n = n := rfl
  rw [e]
  by_cases h6 : n % 8 = 6
  · have : n % 4 ≠ 1 := by omega
    have : n % 8 ≠ 2 := by omega
    simp [*, npairs, Piece.cells, Piece.loose]
  · by_cases h2 : n % 8 = 2
    · have : n % 4 ≠ 1 := by omega
      simp [*, npairs]
    · by_cases h1 : n % 4 = 1
      · simp [h1, h2, h6, npairs, Piece.cells, Piece.loose, Piece.square]
      · simp [h1, h2, h6, npairs, Piece.cells, Piece.loose]

theorem board_spec (n : ℕ) (hn : n₀ ≤ n) : BoardSpec n := by
  unfold BoardSpec
  rw [hcount_iff, npairs_slide, length_uncovered_slide hn]
  obtain ⟨c03, c1, c2⟩ := card_bases_mod4 n
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · have := c03 (Or.inl h); split_ifs <;> omega
  · have := c1 h; split_ifs <;> omega
  · have := c2 h; split_ifs <;> omega
  · have := c03 (Or.inr h); split_ifs <;> omega

/-- **`BoardObl`** -/
theorem board_obl : BoardObl := board_spec

end PowerProducts.Slide
