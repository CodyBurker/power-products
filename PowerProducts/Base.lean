import PowerProducts.Gadget
import PowerProducts.Core

/-!
# The base selection (WP2; §2 of `research/proof_draft.md`)

Gadgets are ordered by their max cell. The gadgets with `k = 1` of the first `t = coreT r` fixed
tiles are excluded (their cells form the core). For a threshold `A`, `gcount r A` counts the
remaining gadgets with max cell ≤ `A`, and `baseSet r A` is the set of their cells.

* `card_baseSet`: `|baseSet r A| = 4 · gcount r A` (gadgets have 4 distinct cells).
* `gcount_succ_le`: the count grows by at most one per step, so the least `A` with
  `gcount r A ≥ G` has `gcount r A = G` exactly (`gcount_selA`).
-/

namespace PowerProducts

/-- `x` belongs to a gadget reserved for the core. -/
noncomputable def coreCell (r x : ℕ) : Prop := rough x = 1 ∧ tileOf (sv x) ∈ fixedTiles.take (coreT r)

/-- `x` is the max cell of its gadget. -/
noncomputable def topCell (x : ℕ) : Prop := (tileOf (sv x)).t4 = sv x

noncomputable def gcount (r A : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x)).card

noncomputable def baseSet (r A : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 A).filter (fun x => cellMax x ≤ A ∧ ¬ coreCell r x)

/-- The core exclusion is a property of the gadget. -/
theorem coreCell_of_cell {r x y : ℕ} (hx : 0 < x) (hy : y ∈ gadgetCells (tileOf (sv x)) (rough x)) :
    coreCell r y ↔ coreCell r x := by
  obtain ⟨h1, h2⟩ := gadget_of_cell hx hy
  simp only [coreCell, h1, h2]

theorem topCell_iff {x : ℕ} (hx : 0 < x) : topCell x ↔ cellMax x = x := by
  constructor
  · intro h
    simp only [cellMax, topCell] at h ⊢
    rw [h, val_sv_mul_rough hx]
  · intro h
    simp only [cellMax] at h
    have e := val_sv_mul_rough hx
    have hk := rough_pos hx
    have : V4.val (tileOf (sv x)).t4 = V4.val (sv x) := by
      apply Nat.eq_of_mul_eq_mul_right hk; omega
    obtain ⟨h1, -⟩ := smooth_rough_unique (k := 1) (l := 1) (by norm_num) (by norm_num)
      (by simpa using this)
    exact h1

theorem gcount_succ_le (r A : ℕ) : gcount r (A + 1) ≤ gcount r A + 1 := by
  classical
  simp only [gcount]
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_le _ _
  · omega

theorem gcount_mono (r : ℕ) {A B : ℕ} (h : A ≤ B) : gcount r A ≤ gcount r B := by
  classical
  apply Finset.card_le_card
  intro x
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rintro ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨h1, le_trans h2 h⟩, h3⟩

theorem gadgetCells_nodup (τ : Tile) (hτ : τ.Good) {k : ℕ} (hk : 0 < k) : (gadgetCells τ k).Nodup := by
  obtain ⟨-, h12, h23, h34, -⟩ := hτ
  have m : ∀ a b : ℕ, a < b → a * k < b * k := fun a b h => Nat.mul_lt_mul_of_pos_right h hk
  have a1 := m _ _ h12; have a2 := m _ _ h23; have a3 := m _ _ h34
  simp only [gadgetCells, Tile.cells, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> omega

theorem cellMax_mem_cells {x : ℕ} (_hx : 0 < x) : cellMax x ∈ gadgetCells (tileOf (sv x)) (rough x) := by
  simp only [gadgetCells, Tile.cells, List.map_cons, List.map_nil, List.mem_cons, cellMax]
  simp

theorem topCell_cellMax {x : ℕ} (hx : 0 < x) : cellMax (cellMax x) = cellMax x := by
  rw [cellMax_of_cell hx (cellMax_mem_cells hx)]

theorem cellMax_pos {x : ℕ} (hx : 0 < x) : 0 < cellMax x := lt_of_lt_of_le hx (le_cellMax hx)

/-- The base set has exactly four cells per gadget. -/
theorem card_baseSet (r A : ℕ) : (baseSet r A).card = 4 * gcount r A := by
  classical
  set T := (Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x) with hT
  have hmap : ∀ x ∈ baseSet r A, cellMax x ∈ T := by
    intro x hx
    simp only [baseSet, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hx
    have hx0 : 0 < x := by omega
    simp only [hT, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨cellMax_pos hx0, h2⟩, (topCell_iff (cellMax_pos hx0)).2 (topCell_cellMax hx0), ?_⟩
    rwa [coreCell_of_cell hx0 (cellMax_mem_cells hx0)]
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ y ∈ T, ((baseSet r A).filter (fun x => cellMax x = y)).card = 4 := by
    intro y hy
    simp only [hT, Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨⟨hy1, hyA⟩, htop, hcore⟩ := hy
    have hy0 : 0 < y := by omega
    have hymax : cellMax y = y := (topCell_iff hy0).1 htop
    have heq : (baseSet r A).filter (fun x => cellMax x = y) =
        (gadgetCells (tileOf (sv y)) (rough y)).toFinset := by
      ext x
      simp only [baseSet, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
      constructor
      · rintro ⟨⟨⟨h1, -⟩, -, -⟩, hxy⟩
        have hx0 : 0 < x := by omega
        have hm := cellMax_mem_cells hx0
        rw [hxy] at hm
        obtain ⟨g1, g2⟩ := gadget_of_cell hx0 hm
        rw [g1, g2]
        exact mem_gadgetCells_self hx0
      · intro hc
        have hcm := cellMax_of_cell hy0 hc
        rw [hymax] at hcm
        have hx0 : 0 < x := by
          simp only [gadgetCells, List.mem_map] at hc
          obtain ⟨v, -, rfl⟩ := hc
          exact Nat.mul_pos (V4.val_pos v) (rough_pos hy0)
        refine ⟨⟨⟨hx0, ?_⟩, by omega, ?_⟩, hcm⟩
        · have := le_cellMax hx0; omega
        · rwa [coreCell_of_cell hy0 hc]
    rw [heq, List.toFinset_card_of_nodup (gadgetCells_nodup _ (tileOf_good _) (rough_pos hy0))]
    simp [gadgetCells, Tile.cells]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- The cells `6k`, `k` 7-rough and `k > 1`, are tops of the tile `{1, 2, 3, 6}` and never core
cells; so `gcount r A ≥ Φ(A/6) − 1` and the count is unbounded. -/
theorem gcount_ge_six (r A : ℕ) : roughCount (A / 6) ≤ gcount r A + 1 := by
  classical
  have hv : (tileOf (1, 1, 0, 0)).t4 = (1, 1, 0, 0) := by decide +kernel
  have hval : V4.val (1, 1, 0, 0) = 6 := by decide
  have h := card_fiber_sv A (1, 1, 0, 0)
  rw [hval] at h
  rw [← h]
  have hsub : ((Finset.Icc 1 A).filter (fun x => sv x = (1, 1, 0, 0))) ⊆
      insert 6 ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    by_cases h6 : x = 6
    · simp [h6]
    · apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨h1, h2⟩, by simp only [topCell, h3, hv], ?_⟩
      rintro ⟨hk, -⟩
      apply h6
      have := val_sv_mul_rough (show 0 < x by omega)
      rw [h3, hk, hval] at this
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem gcount_unbounded (r G : ℕ) : ∃ A, G ≤ gcount r A := by
  refine ⟨6 * (210 * (G + 1)), ?_⟩
  have h := gcount_ge_six r (6 * (210 * (G + 1)))
  rw [Nat.mul_div_cancel_left _ (by norm_num), show 210 * (G + 1) = 210 * (G + 1) + 0 from rfl,
    roughCount_mul_add] at h
  simp [roughCount] at h
  omega

/-- The selection threshold: the least `A` with at least `G` non-core gadgets of max cell ≤ A. -/
noncomputable def selA (r G : ℕ) : ℕ := Nat.find (gcount_unbounded r G)

theorem gcount_selA (r G : ℕ) : gcount r (selA r G) = G := by
  have h1 : G ≤ gcount r (selA r G) := Nat.find_spec (gcount_unbounded r G)
  have hmin : ∀ m < selA r G, ¬ G ≤ gcount r m := fun m hm => Nat.find_min (gcount_unbounded r G) hm
  rcases Nat.eq_zero_or_pos (selA r G) with h0 | hpos
  · have : gcount r 0 = 0 := by classical simp [gcount]
    rw [h0, this] at h1 ⊢
    omega
  · have h2 := hmin (selA r G - 1) (by omega)
    have h3 := gcount_succ_le r (selA r G - 1)
    rw [Nat.sub_add_cancel hpos] at h3
    omega

end PowerProducts
