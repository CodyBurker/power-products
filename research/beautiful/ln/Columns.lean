import LN.TileFrame

/-!
# Columns, stacks and the column form of the frame theorem (agent LN)

* `isBase N x` (linear form): `x ≡ 0 (mod 4)`, or `x ≡ 2 (mod 4)` and `2x ≤ N`, or `x` odd and
  `4x ≤ N`. `frameBases N`, `frameExps N`: the bases and the exponents among `1..N`.
  `mem_frameExps`: the exponents are the two chains `O` (odd, `> N/4`) and `V` (`≡ 2 mod 4`,
  `> N/2`) of TILING v3 §1.
* `columns_perm`: the bases are exactly the disjoint union of the columns
  `column N k = [k, 2k, …, k·2^(height N k − 1)]`, `k` odd, `4k ≤ N` (`oddCols N`).
* `stack k i bs`: blocks `bs` stacked in column `k` from level `i` upwards; `stack_cells`: they
  cover the levels `i, …, i + Σ|b| − 1`.
* `solution_of_columns`: **column form of the frame theorem**: give, for every column `k`, a start
  level and a list of blocks (signed exponent lists), and extra pieces; the cells not covered by
  blocks (`uncovered`) are accounted for, together with all exponents, by one permutation
  hypothesis; blocks have signed sum 0; `Σ D + Σ excess = 0`.
-/

namespace PowerProducts.TileFrame

open PowerProducts

/-! ## Bases and exponents -/

/-- Base predicate (odd part `≤ N/4`), in linear form. -/
def isBase (N x : ℕ) : Bool :=
  decide (x % 4 = 0 ∨ (x % 4 = 2 ∧ 2 * x ≤ N) ∨ (x % 2 = 1 ∧ 4 * x ≤ N))

def frameBases (N : ℕ) : List ℕ := (List.range' 1 N).filter (isBase N)

def frameExps (N : ℕ) : List ℕ := (List.range' 1 N).filter (fun x => !isBase N x)

theorem bases_exps_perm (N : ℕ) : (frameBases N ++ frameExps N).Perm (List.range' 1 N) :=
  List.filter_append_perm _ _

theorem mem_frameBases {N x : ℕ} : x ∈ frameBases N ↔ 1 ≤ x ∧ x ≤ N ∧
    (x % 4 = 0 ∨ (x % 4 = 2 ∧ 2 * x ≤ N) ∨ (x % 2 = 1 ∧ 4 * x ≤ N)) := by
  simp only [frameBases, List.mem_filter, List.mem_range'_1, isBase, decide_eq_true_eq]
  omega

/-- The exponents: the odd numbers in `(N/4, N]` and the numbers `≡ 2 (mod 4)` in `(N/2, N]`. -/
theorem mem_frameExps {N x : ℕ} : x ∈ frameExps N ↔ 1 ≤ x ∧ x ≤ N ∧
    ((x % 2 = 1 ∧ N < 4 * x) ∨ (x % 4 = 2 ∧ N < 2 * x)) := by
  simp only [frameExps, List.mem_filter, List.mem_range'_1, isBase, Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

theorem nodup_frameBases (N : ℕ) : (frameBases N).Nodup := List.Nodup.filter _ List.nodup_range'

/-! ## Columns -/

/-- number of levels of column `k`: the `i` with `k·2^i ≤ N` -/
def height (N k : ℕ) : ℕ := Nat.log 2 (N / k) + 1

def column (N k : ℕ) : List ℕ := (List.range (height N k)).map fun i => k * 2 ^ i

/-- the odd `k` with `4k ≤ N`, increasing -/
def oddCols (N : ℕ) : List ℕ := (List.range' 1 (N / 4)).filter (fun k => k % 2 == 1)

theorem mem_oddCols {N k : ℕ} : k ∈ oddCols N ↔ k % 2 = 1 ∧ 4 * k ≤ N := by
  simp only [oddCols, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  omega

theorem lt_height {N k i : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) : i < height N k ↔ k * 2 ^ i ≤ N := by
  have hd : N / k ≠ 0 := (Nat.div_pos hkN hk).ne'
  rw [height, Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) hd,
    Nat.le_div_iff_mul_le hk, mul_comm]

/-- Unique binary decomposition. -/
theorem odd_mul_two_pow_inj : ∀ {k k' i i' : ℕ}, k % 2 = 1 → k' % 2 = 1 →
    k * 2 ^ i = k' * 2 ^ i' → k = k' ∧ i = i'
  | k, k', 0, 0, _, _, h => by simpa using h
  | k, k', 0, i' + 1, hk, _, h => by
      exfalso; simp only [pow_zero, mul_one, pow_succ, ← mul_assoc] at h
      generalize k' * 2 ^ i' = m at h; omega
  | k, k', i + 1, 0, _, hk', h => by
      exfalso; simp only [pow_zero, mul_one, pow_succ, ← mul_assoc] at h
      generalize k * 2 ^ i = m at h; omega
  | k, k', i + 1, i' + 1, hk, hk', h => by
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
      have := odd_mul_two_pow_inj hk hk' (Nat.eq_of_mul_eq_mul_right (by norm_num) h)
      omega

theorem nodup_column (N k : ℕ) (hk : 1 ≤ k) : (column N k).Nodup := by
  refine List.nodup_range.map ?_
  intro i j h
  have h' : 2 ^ i = 2 ^ j := Nat.eq_of_mul_eq_mul_left (by omega) h
  exact Nat.pow_right_injective le_rfl h'

theorem mem_columns {N x : ℕ} : x ∈ (oddCols N).flatMap (column N) ↔ x ∈ frameBases N := by
  simp only [List.mem_flatMap, column, List.mem_map, List.mem_range, mem_oddCols]
  constructor
  · rintro ⟨k, ⟨hk, hkN⟩, i, hi, rfl⟩
    rw [lt_height (by omega) (by omega)] at hi
    rw [mem_frameBases]
    have h1 : 0 < k * 2 ^ i := Nat.mul_pos (by omega) (by positivity)
    refine ⟨h1, hi, ?_⟩
    rcases i with _ | _ | i
    · omega
    · omega
    · left
      have : k * 2 ^ (i + 2) = (k * 2 ^ i) * 4 := by ring
      rw [this]; omega
  · intro hx
    rw [mem_frameBases] at hx
    obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := x) (by omega)
    have hm2 : m % 2 = 1 := Nat.odd_iff.1 hm
    have h4 : 4 * m ≤ N := by
      rcases i with _ | _ | i
      · simp at hx; omega
      · simp at hx; omega
      · have e : 2 ^ (i + 1 + 1) * m = (2 ^ i * m) * 4 := by ring
        have h1 : m ≤ 2 ^ i * m := Nat.le_mul_of_pos_left m (by positivity)
        rw [e] at hx
        omega
    refine ⟨m, ⟨hm2, h4⟩, i, ?_, by ring⟩
    rw [lt_height (by omega) (by omega), mul_comm]
    exact hx.2.1

theorem nodup_columns (N : ℕ) : ((oddCols N).flatMap (column N)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun k hk => nodup_column N k (by rw [mem_oddCols] at hk; omega), ?_⟩
  refine (List.Nodup.filter _ List.nodup_range').pairwise_of_forall_ne ?_
  intro k hk k' hk' hne
  rw [← oddCols, mem_oddCols] at hk hk'
  simp only [Function.onFun, List.disjoint_left, column, List.mem_map]
  rintro x ⟨i, -, rfl⟩ ⟨i', -, h⟩
  exact hne (odd_mul_two_pow_inj hk'.1 hk.1 h).1.symm

/-- **The bases are the disjoint union of the columns.** -/
theorem columns_perm (N : ℕ) : ((oddCols N).flatMap (column N)).Perm (frameBases N) :=
  (List.perm_ext_iff_of_nodup (nodup_columns N) (nodup_frameBases N)).2 fun _ => mem_columns

/-! ## Stacks -/

/-- Blocks stacked in column `k` from level `i` upwards. -/
def stack (k : ℕ) : ℕ → List (List (ℕ × Bool)) → List Tile
  | _, [] => []
  | i, b :: bs => ⟨k, i, b⟩ :: stack k (i + b.length) bs

/-- total height of a list of blocks -/
def blocksLen (bs : List (List (ℕ × Bool))) : ℕ := (bs.map List.length).sum

theorem stack_cells (k : ℕ) : ∀ (i : ℕ) (bs : List (List (ℕ × Bool))),
    (stack k i bs).flatMap Tile.cells =
      (List.range (blocksLen bs)).map fun j => k * 2 ^ (i + j)
  | _, [] => by simp [stack, blocksLen]
  | i, b :: bs => by
      have ih := stack_cells k (i + b.length) bs
      simp only [stack, List.flatMap_cons, ih, blocksLen, List.map_cons, List.sum_cons,
        List.range_add, List.map_append, List.map_map, Tile.cells] at *
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp]
      ring_nf

theorem stack_exps (k : ℕ) : ∀ (i : ℕ) (bs : List (List (ℕ × Bool))),
    (stack k i bs).flatMap Tile.exps = bs.flatMap (List.map Prod.fst)
  | _, [] => rfl
  | i, b :: bs => by simp [stack, stack_exps k (i + b.length) bs, Tile.exps]

theorem stack_D (k : ℕ) : ∀ (i : ℕ) (bs : List (List (ℕ × Bool))),
    (stack k i bs).map Tile.D = bs.map (wsum 0)
  | _, [] => rfl
  | i, b :: bs => by simp [stack, stack_D k (i + b.length) bs, Tile.D]

theorem mem_stack {k i : ℕ} {bs : List (List (ℕ × Bool))} {t : Tile} :
    t ∈ stack k i bs → t.ents ∈ bs := by
  induction bs generalizing i with
  | nil => simp [stack]
  | cons b bs ih =>
      simp only [stack, List.mem_cons]
      rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih h)

/-! ## The column form of the frame theorem -/

/-- the cells of column `k` below level `s` and from level `s + ℓ` on (not covered by blocks
of total height `ℓ` stacked from level `s`) -/
def uncoveredCol (N k s ℓ : ℕ) : List ℕ :=
  (List.range s).map (fun j => k * 2 ^ j) ++
    (List.range (height N k - s - ℓ)).map (fun j => k * 2 ^ (s + ℓ + j))

theorem column_split (N k s ℓ : ℕ) (h : s + ℓ ≤ height N k) :
    (((List.range ℓ).map fun j => k * 2 ^ (s + j)) ++ uncoveredCol N k s ℓ).Perm (column N k) := by
  have hr : List.range (height N k) =
      List.range s ++ ((List.range ℓ).map (s + ·) ++
        (List.range (height N k - s - ℓ)).map (s + ℓ + ·)) := by
    conv_lhs => rw [show height N k = s + (ℓ + (height N k - s - ℓ)) by omega]
    rw [List.range_add, List.range_add, List.map_append, List.map_map]
    congr 3
    funext j; simp [Function.comp]; ring
  rw [column, hr, uncoveredCol]
  simp only [List.map_append, List.map_map]
  have e1 : ((fun i => k * 2 ^ i) ∘ (s + ·)) = fun j => k * 2 ^ (s + j) := rfl
  have e2 : ((fun i => k * 2 ^ i) ∘ (s + ℓ + ·)) = fun j => k * 2 ^ (s + ℓ + j) := rfl
  rw [e1, e2, List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

/-- the tiles of a column layout -/
def colTiles (N : ℕ) (start : ℕ → ℕ) (blocks : ℕ → List (List (ℕ × Bool))) : List Tile :=
  (oddCols N).flatMap fun k => stack k (start k) (blocks k)

/-- the cells of all columns not covered by the blocks -/
def uncovered (N : ℕ) (start : ℕ → ℕ) (blocks : ℕ → List (List (ℕ × Bool))) : List ℕ :=
  (oddCols N).flatMap fun k => uncoveredCol N k (start k) (blocksLen (blocks k))

theorem colTiles_cells (N : ℕ) (start : ℕ → ℕ) (blocks : ℕ → List (List (ℕ × Bool)))
    (hfit : ∀ k ∈ oddCols N, start k + blocksLen (blocks k) ≤ height N k) :
    ((colTiles N start blocks).flatMap Tile.cells ++ uncovered N start blocks).Perm
      (frameBases N) := by
  refine List.Perm.trans ?_ (columns_perm N)
  simp only [colTiles, uncovered, List.flatMap_assoc]
  refine List.Perm.trans ?_ (List.Perm.flatMap_left _ fun k hk =>
    column_split N k (start k) (blocksLen (blocks k)) (hfit k hk))
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_flatMap, stack_cells, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [List.count_append]

/-- **Column form of the frame theorem.** For each column `k` (odd, `4k ≤ 2n`): a start level and
blocks stacked from it; extra pieces. Hypotheses:
* `hfit`: the blocks fit in their column;
* `hnum`: the cells of the pieces and all exponents (of blocks and pieces) are, up to order, the
  uncovered cells and the exponents `frameExps (2n)`;
* `hzero`: every block has signed sum 0; `hvalid`: the pieces are valid;
* `hbal`: `Σ D(block) + Σ excess(piece) = 0`. -/
theorem solution_of_columns (n : ℕ) (start : ℕ → ℕ) (blocks : ℕ → List (List (ℕ × Bool)))
    (pieces : List Piece)
    (hfit : ∀ k ∈ oddCols (2 * n), start k + blocksLen (blocks k) ≤ height (2 * n) k)
    (hnum : (pieces.flatMap Piece.cells ++
        ((oddCols (2 * n)).flatMap blocks).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncovered (2 * n) start blocks ++ frameExps (2 * n)))
    (hzero : ∀ k ∈ oddCols (2 * n), ∀ b ∈ blocks k, ssum b = 0)
    (hvalid : ∀ p ∈ pieces, p.Valid)
    (hbal : (((oddCols (2 * n)).flatMap blocks).map (wsum 0)).sum +
        (pieces.map Piece.excess).sum = 0) :
    Nonempty (Solution n) := by
  set N := 2 * n
  have hexps : (colTiles N start blocks).flatMap Tile.exps =
      ((oddCols N).flatMap blocks).flatMap (List.map Prod.fst) := by
    simp only [colTiles, List.flatMap_assoc, stack_exps]
  have hD : (colTiles N start blocks).map Tile.D = ((oddCols N).flatMap blocks).map (wsum 0) := by
    simp only [colTiles, List.map_flatMap, stack_D]
  refine solution_of_tiling n
    { tiles := colTiles N start blocks
      pieces := pieces
      perm := ?_
      zero_sum := ?_
      pieces_valid := hvalid
      balance := by rw [hD]; exact hbal }
  · refine List.Perm.trans ?_ (bases_exps_perm N)
    have hc := colTiles_cells N start blocks hfit
    unfold allCells allExps
    rw [hexps]
    rw [List.perm_iff_count] at hc hnum ⊢
    intro a
    have h1 := hc a
    have h2 := hnum a
    simp only [List.count_append] at h1 h2 ⊢
    omega
  · intro t ht
    simp only [colTiles, List.mem_flatMap] at ht
    obtain ⟨k, hk, ht⟩ := ht
    exact hzero k hk t.ents (mem_stack ht)

end PowerProducts.TileFrame
