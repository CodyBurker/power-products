import LN.Chains

/-!
# Board facts for the slide design (agent LN, round 4, task 3)

* `height_ge_three`: every column `k` (odd, `4k ≤ N`) has at least 3 cells.
* `height_one`: column 1 has `⌊log₂ N⌋ + 1` cells.
* `length_uncoveredU`, `length_uncoveredU_of`, `length_uncoveredU_single`: the number of uncovered
  cells, in general and when only column 1 has uncovered cells.
* `piece_pairs`: a piece list uses as many cells as exponents (`P` = number of piece pairs).
* `hcount_iff`: the board count `hcount` of `solution_of_inventory` is `#bases + P = u + n`;
  `hcount_of_class`: per class `n mod 4` with `card_bases_mod4`:
  `n ≡ 0, 3`: `P = u`;   `n ≡ 1`: `P = u + 1`;   `n ≡ 2`: `P + 1 = u`.
* the slide design's piece lists: `[]` (`P = 0`), `[loose z]` (`P = 1`), `[loose z, square p e]` (`P = 3`).
-/

namespace PowerProducts.TileFrame

open PowerProducts

theorem height_ge_three {N k : ℕ} (hk : 1 ≤ k) (h4 : 4 * k ≤ N) : 3 ≤ height N k := by
  have := (lt_height (N := N) (k := k) (i := 2) hk (by omega)).2 (by norm_num; omega)
  omega

theorem height_ge_three_of_mem {N k : ℕ} (hk : k ∈ oddCols N) : 3 ≤ height N k := by
  rw [mem_oddCols] at hk; exact height_ge_three (by omega) hk.2

theorem height_one (N : ℕ) : height N 1 = Nat.log 2 N + 1 := by simp [height]

/-- `uncoveredU` cell count -/
theorem length_uncoveredU (N : ℕ) (start use : ℕ → ℕ) : (uncoveredU N start use).length =
    ((oddCols N).map fun k => start k + (height N k - start k - use k)).sum := by
  simp [uncoveredU, List.length_flatMap, length_uncoveredCol]

/-- with the usable windows inside the columns, the uncovered cells are the heights minus the uses -/
theorem length_uncoveredU_of (N : ℕ) (start use : ℕ → ℕ)
    (h : ∀ k ∈ oddCols N, start k + use k ≤ height N k) :
    (uncoveredU N start use).length + ((oddCols N).map use).sum = ((oddCols N).map (height N)).sum := by
  rw [length_uncoveredU, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro k hk; have := h k hk; omega

/-- if every column but column 1 is used entirely, the uncovered cells are those of column 1 -/
theorem length_uncoveredU_single (N : ℕ) (start use : ℕ → ℕ) (h4 : 4 ≤ N)
    (h : ∀ k ∈ oddCols N, k ≠ 1 → start k = 0 ∧ use k = height N k) :
    (uncoveredU N start use).length = start 1 + (height N 1 - start 1 - use 1) := by
  rw [length_uncoveredU]
  have h1 : (1 : ℕ) ∈ oddCols N := mem_oddCols.2 ⟨rfl, h4⟩
  have hnd : (oddCols N).Nodup := List.Nodup.filter _ List.nodup_range'
  have hl := List.perm_cons_erase h1
  rw [(hl.map _).sum_eq]
  simp only [List.map_cons, List.sum_cons]
  have hz : (((oddCols N).erase 1).map fun k => start k + (height N k - start k - use k)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have hk1 : k ≠ 1 := fun e => by
      subst e; exact (List.Nodup.not_mem_erase hnd) hk
    have := h k (List.mem_of_mem_erase hk) hk1
    omega
  omega

/-! ## Pieces and the board count -/

theorem piece_pairs (ps : List Piece) :
    (ps.flatMap Piece.cells).length = (ps.flatMap Piece.exps).length := by
  simp [List.length_flatMap, Piece.cells, Piece.exps]

/-- the number of piece pairs -/
def npairs (ps : List Piece) : ℕ := (ps.flatMap Piece.cells).length

theorem hcount_iff (n : ℕ) (ps : List Piece) (U : List ℕ) :
    (frameBases (2 * n)).length + (ps.flatMap Piece.cells).length + (ps.flatMap Piece.exps).length =
      2 * U.length + (frameExps (2 * n)).length ↔
    (frameBases (2 * n)).length + npairs ps = U.length + n := by
  have h1 := piece_pairs ps
  have h2 := card_frameBases' (2 * n)
  unfold npairs
  omega

/-- **The board count, per class.** -/
theorem hcount_of_class (n : ℕ) (ps : List Piece) (U : List ℕ)
    (h : ((n % 4 = 0 ∨ n % 4 = 3) ∧ npairs ps = U.length) ∨
      (n % 4 = 1 ∧ npairs ps = U.length + 1) ∨ (n % 4 = 2 ∧ npairs ps + 1 = U.length)) :
    (frameBases (2 * n)).length + (ps.flatMap Piece.cells).length + (ps.flatMap Piece.exps).length =
      2 * U.length + (frameExps (2 * n)).length := by
  rw [hcount_iff]
  obtain ⟨c03, c1, c2⟩ := card_bases_mod4 n
  rcases h with ⟨hc, hp⟩ | ⟨hc, hp⟩ | ⟨hc, hp⟩
  · have := c03 hc; omega
  · have := c1 hc; omega
  · have := c2 hc; omega

@[simp] theorem npairs_nil : npairs [] = 0 := rfl
@[simp] theorem npairs_loose (z : ℕ) : npairs [Piece.loose z] = 1 := rfl
@[simp] theorem npairs_loose_square (z p e : ℕ) : npairs [Piece.loose z, Piece.square p e] = 3 := rfl

/-- `n ≡ 0, 3 (mod 4)` with the loose exponent only: one uncovered cell -/
theorem hcount_loose03 (n z : ℕ) (U : List ℕ) (hn : n % 4 = 0 ∨ n % 4 = 3) (hU : U.length = 1) :
    (frameBases (2 * n)).length + ([Piece.loose z].flatMap Piece.cells).length +
      ([Piece.loose z].flatMap Piece.exps).length = 2 * U.length + (frameExps (2 * n)).length :=
  hcount_of_class n _ U (Or.inl ⟨hn, by simp [hU]⟩)

/-- `n ≡ 1 (mod 4)`: loose exponent and square, two uncovered cells -/
theorem hcount_square1 (n z p e : ℕ) (U : List ℕ) (hn : n % 4 = 1) (hU : U.length = 2) :
    (frameBases (2 * n)).length + ([Piece.loose z, Piece.square p e].flatMap Piece.cells).length +
      ([Piece.loose z, Piece.square p e].flatMap Piece.exps).length =
      2 * U.length + (frameExps (2 * n)).length :=
  hcount_of_class n _ U (Or.inr (Or.inl ⟨hn, by simp [hU]⟩))

/-- `n ≡ 2 (mod 8)`: no piece, one uncovered cell -/
theorem hcount_nil2 (n : ℕ) (U : List ℕ) (hn : n % 4 = 2) (hU : U.length = 1) :
    (frameBases (2 * n)).length + (([] : List Piece).flatMap Piece.cells).length +
      (([] : List Piece).flatMap Piece.exps).length = 2 * U.length + (frameExps (2 * n)).length :=
  hcount_of_class n _ U (Or.inr (Or.inr ⟨hn, by simp [hU]⟩))

/-- `n ≡ 6 (mod 8)`: the loose `1^(2^t)`, two uncovered cells -/
theorem hcount_loose2 (n z : ℕ) (U : List ℕ) (hn : n % 4 = 2) (hU : U.length = 2) :
    (frameBases (2 * n)).length + ([Piece.loose z].flatMap Piece.cells).length +
      ([Piece.loose z].flatMap Piece.exps).length = 2 * U.length + (frameExps (2 * n)).length :=
  hcount_of_class n _ U (Or.inr (Or.inr ⟨hn, by simp [hU]⟩))

end PowerProducts.TileFrame
