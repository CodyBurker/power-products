import Slide.Board
import Slide.Spec

/-!
# The cell side of `CoverSpec` (agent LN, round 7)

For `P = params n`, `n ≥ n₀`:

* `uncoveredCol_slide`: column by column, the uncovered cells are `1` and (`n ≡ 6 mod 8`) `2^tl`
  in column 1, `p` in column `p` (`n ≡ 1 mod 4`), nothing elsewhere;
* `uncovered_perm`: `uncoveredU (2n) (start n) (use n) ~ [1] ++ [2^tl | n ≡ 6 (8)] ++ [p | n ≡ 1 (4)]`;
* `pieces_cells`, `pieces_exps`: the cells and exponents of the pieces, explicitly;
* `cover_of_exps`: **the reduction of `CoverSpec` to exponents only**: if

      bexps (T3 ++ T5 ++ T6 ++ Q) ++ zs ++ sqs ~ frameExps (2n) ++ ones

  with `zs = [z]` unless `n ≡ 2, 6 (mod 8)` (then `[]`), `sqs = [p², e, 2e]` if `n ≡ 1 (mod 4)`
  (else `[]`) and `ones = [1]` if `n ≡ 2 (mod 8)` (else `[]`), then `CoverSpec n`.
  (The cell `1` and, for `n ≡ 6`, the cell/exponent `2^tl` cancel; `p` cancels; `p²` is a cell of
  the square piece that is an exponent of the board; for `n ≡ 2` the uncovered cell `1` is the
  exponent `1` of the 1-triple.)
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-- a `flatMap` that is non-empty at two distinct members only -/
theorem flatMap_two_perm {l : List ℕ} (hnd : l.Nodup) {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l)
    (L M : List ℕ) (c : Prop) [Decidable c] :
    (l.flatMap fun k => (if k = a then L else []) ++ (if k = b ∧ c then M else [])).Perm
      (L ++ if c then M else []) := by
  rw [List.perm_iff_count]
  intro x
  rw [List.count_flatMap]
  have e : ∀ k ∈ l, (List.count x ∘ fun k => (if k = a then L else []) ++
      (if k = b ∧ c then M else [])) k =
      (if k = a then L.count x else 0) + (if k = b then (if c then M.count x else 0) else 0) := by
    intro k _
    simp only [Function.comp, List.count_append]
    split_ifs <;> simp_all
  rw [List.map_congr_left e, List.sum_map_add, sum_ite_mem hnd ha, sum_ite_mem hnd hb,
    List.count_append]
  split_ifs <;> simp

theorem uncoveredCol_slide {n k : ℕ} (hn : n₀ ≤ n) (hk : k ∈ oddCols (2 * n)) :
    uncoveredCol (2 * n) k (start n k) (use n k) =
      (if k = 1 then [1] ++ (if n % 8 = 6 then [2 ^ Nat.log 2 (2 * n)] else []) else []) ++
      (if k = sqp n ∧ n % 4 = 1 then [sqp n] else []) := by
  have hpack := (pack_spec n hn k hk).1
  unfold n₀ at hn
  have hp63 := sqp_ge hn
  by_cases h1 : k = 1
  · subst h1
    have hh := height_one (2 * n)
    have h13 : 13 ≤ height (2 * n) 1 := height_ge_of (i := 12) le_rfl (by norm_num; omega)
    have hs : start n 1 = 1 := by unfold start; simp
    have hp1 : ¬ (1 = sqp n ∧ n % 4 = 1) := by omega
    simp only [hp1, if_true, if_false, List.append_nil]
    unfold uncoveredCol
    rw [hs]
    by_cases h6 : n % 8 = 6
    · have hu : use n 1 = Nat.log 2 (2 * n) - 1 := by unfold use; rw [hs]; simp [h6]; omega
      rw [hu, show height (2 * n) 1 - 1 - (Nat.log 2 (2 * n) - 1) = 1 by omega]
      simp [h6]; omega
    · have hu : use n 1 = Nat.log 2 (2 * n) := by unfold use; rw [hs]; simp [h6]; omega
      rw [hu, show height (2 * n) 1 - 1 - Nat.log 2 (2 * n) = 0 by omega]
      simp [h6]
  · by_cases hp : k = sqp n ∧ n % 4 = 1
    · obtain ⟨rfl, h4⟩ := hp
      have hs : start n (sqp n) = 1 := by unfold start; simp [h4]
      have hu : use n (sqp n) = height (2 * n) (sqp n) - 1 := by
        unfold use; rw [hs]; simp [h1]
      unfold uncoveredCol
      rw [hs, hu, show height (2 * n) (sqp n) - 1 - (height (2 * n) (sqp n) - 1) = 0 by omega]
      simp [h1, h4]
    · have hs : start n k = 0 := by
        unfold start; split_ifs <;> omega
      have hu : use n k = height (2 * n) k := by unfold use; rw [hs]; simp [h1]
      unfold uncoveredCol
      rw [hs, hu]
      simp [h1, hp]

/-- **The uncovered cells.** -/
theorem uncovered_perm {n : ℕ} (hn : n₀ ≤ n) :
    (uncoveredU (2 * n) (start n) (use n)).Perm
      ([1] ++ (if n % 8 = 6 then [2 ^ Nat.log 2 (2 * n)] else []) ++
        (if n % 4 = 1 then [sqp n] else [])) := by
  have hn' := hn
  unfold n₀ at hn'
  have hp63 := sqp_ge hn'
  have hpodd := (sqp_spec n (by omega)).1
  have hpmem : sqp n ∈ oddCols (2 * n) :=
    mem_oddCols.2 ⟨hpodd, by have := eight_sqp_le hn'; omega⟩
  have h1mem : (1 : ℕ) ∈ oddCols (2 * n) := mem_oddCols.2 ⟨rfl, by omega⟩
  unfold uncoveredU
  rw [List.flatMap_congr (fun k hk => uncoveredCol_slide hn hk)]
  exact flatMap_two_perm (nodup_oddCols _) h1mem hpmem _ _ _

/-! ## The pieces -/

theorem pieces_cells (n : ℕ) : (params n).pieces.flatMap Piece.cells =
    (if n % 8 = 2 then [] else [1]) ++ (if n % 4 = 1 then [sqp n ^ 2, sqp n] else []) := by
  show (((if n % 8 = 6 then [Piece.loose (2 ^ Nat.log 2 (2 * n))]
    else if n % 8 = 2 then [] else [Piece.loose (params n).z]) ++
      (if (if n % 4 = 1 then 1 else 0) = 1 then [Piece.square (sqp n) (params n).e] else [])).flatMap
      Piece.cells) = _
  by_cases h6 : n % 8 = 6
  · have : n % 8 ≠ 2 := by omega
    have : n % 4 ≠ 1 := by omega
    simp [*, Piece.cells, Piece.loose]
  · by_cases h2 : n % 8 = 2
    · have : n % 4 ≠ 1 := by omega
      simp [*]
    · by_cases h4 : n % 4 = 1 <;> simp [*, Piece.cells, Piece.loose, Piece.square]

theorem pieces_exps (n : ℕ) : (params n).pieces.flatMap Piece.exps =
    (if n % 8 = 6 then [2 ^ Nat.log 2 (2 * n)] else if n % 8 = 2 then [] else [(params n).z]) ++
      (if n % 4 = 1 then [(params n).e, 2 * (params n).e] else []) := by
  show (((if n % 8 = 6 then [Piece.loose (2 ^ Nat.log 2 (2 * n))]
    else if n % 8 = 2 then [] else [Piece.loose (params n).z]) ++
      (if (if n % 4 = 1 then 1 else 0) = 1 then [Piece.square (sqp n) (params n).e] else [])).flatMap
      Piece.exps) = _
  by_cases h6 : n % 8 = 6
  · have : n % 8 ≠ 2 := by omega
    have : n % 4 ≠ 1 := by omega
    simp [*, Piece.exps, Piece.loose]
  · by_cases h2 : n % 8 = 2
    · have : n % 4 ≠ 1 := by omega
      simp [*]
    · by_cases h4 : n % 4 = 1 <;> simp [*, Piece.exps, Piece.loose, Piece.square]

/-! ## The reduction -/

/-- the loose exponent, when it is a board exponent (`n ≢ 2, 6 mod 8`) -/
def zs (n : ℕ) : List ℕ := if n % 8 = 2 ∨ n % 8 = 6 then [] else [(params n).z]

/-- the square's contribution `p², e, 2e` (`n ≡ 1 mod 4`) -/
def sqs (n : ℕ) : List ℕ :=
  if n % 4 = 1 then [sqp n ^ 2, (params n).e, 2 * (params n).e] else []

/-- the cell `1` used as an exponent (`n ≡ 2 mod 8`, the 1-triple) -/
def ones (n : ℕ) : List ℕ := if n % 8 = 2 then [1] else []

/-- **`CoverSpec` from the exponents alone.** -/
theorem cover_of_exps {n : ℕ} (hn : n₀ ≤ n)
    (h : ((params n).T3 ++ (params n).T5 ++ (params n).T6 ++ (params n).Q).flatMap
        (List.map Prod.fst) ++ zs n ++ sqs n |>.Perm (frameExps (2 * n) ++ ones n)) :
    CoverSpec n := by
  unfold CoverSpec
  rw [pieces_cells, pieces_exps]
  refine List.Perm.trans ?_ ((uncovered_perm hn).append_right _).symm
  rw [List.perm_iff_count] at h ⊢
  intro x
  have hx := h x
  unfold zs sqs ones at hx
  by_cases h6 : n % 8 = 6
  · have h2 : ¬ n % 8 = 2 := by omega
    have h4 : ¬ n % 4 = 1 := by omega
    simp [List.count_cons, h6, h2, h4] at hx ⊢
    split_ifs at hx ⊢ <;> omega
  · by_cases h2 : n % 8 = 2
    · have h4 : ¬ n % 4 = 1 := by omega
      simp [List.count_cons, h6, h2, h4] at hx ⊢
      split_ifs at hx ⊢ <;> omega
    · by_cases h4 : n % 4 = 1
      · simp [List.count_cons, h6, h2, h4] at hx ⊢
        split_ifs at hx ⊢ <;> omega
      · simp [List.count_cons, h6, h2, h4] at hx ⊢
        split_ifs at hx ⊢ <;> omega

end PowerProducts.Slide
