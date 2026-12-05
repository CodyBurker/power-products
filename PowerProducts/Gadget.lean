import PowerProducts.Tiling

/-!
# Gadgets and the base set (WP2, (B1)–(B2) of `research/proof_draft.md` §2)

Every positive `x` is `val (sv x) · rough x` (smooth part, 7-rough part). Its *gadget* is
`(tileOf (sv x), rough x)`; the gadget's cells are `val tᵢ · rough x`, and its max cell is
`cellMax x = val (tileOf (sv x)).t4 · rough x`. Then
* `x ≤ cellMax x ≤ 6 x`;
* the cells of the gadget of `x` all have the same gadget, hence the same `cellMax`
  (`cellMax_of_cell`), so the *base set* `{x | cellMax x ≤ A}` is a union of whole gadgets;
* consequently every non-base `x ≤ A` satisfies `A < 6 x` (B2: E ∩ [1, A] ⊆ (A/6, A]).
-/

namespace PowerProducts

/-- The smooth exponent vector of `x` (for `x > 0`; junk at 0). -/
noncomputable def sv (x : ℕ) : V4 :=
  if h : 0 < x then Classical.choose (exists_smooth_rough x h) else V4.zero

/-- The 7-rough part of `x`. -/
noncomputable def rough (x : ℕ) : ℕ :=
  if h : 0 < x then Classical.choose (Classical.choose_spec (exists_smooth_rough x h)) else 0

theorem sv_rough_spec {x : ℕ} (hx : 0 < x) :
    Nat.Coprime (rough x) 210 ∧ x = V4.val (sv x) * rough x := by
  simp only [sv, rough, hx, dif_pos]
  exact Classical.choose_spec (Classical.choose_spec (exists_smooth_rough x hx))

theorem rough_coprime {x : ℕ} (hx : 0 < x) : Nat.Coprime (rough x) 210 := (sv_rough_spec hx).1

theorem val_sv_mul_rough {x : ℕ} (hx : 0 < x) : V4.val (sv x) * rough x = x :=
  (sv_rough_spec hx).2.symm

theorem rough_pos {x : ℕ} (hx : 0 < x) : 0 < rough x := by
  rcases Nat.eq_zero_or_pos (rough x) with h | h
  · have := rough_coprime hx; rw [h] at this; norm_num at this
  · exact h

/-- Any decomposition is *the* decomposition. -/
theorem sv_rough_of_eq {x : ℕ} {v : V4} {k : ℕ} (hk : Nat.Coprime k 210) (h : x = V4.val v * k) :
    sv x = v ∧ rough x = k := by
  have hx : 0 < x := by
    rw [h]
    exact Nat.mul_pos (V4.val_pos v) (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk))
  exact smooth_rough_unique (rough_coprime hx) hk ((val_sv_mul_rough hx).trans h)

/-- The max cell of the gadget of `x`. -/
noncomputable def cellMax (x : ℕ) : ℕ := V4.val (tileOf (sv x)).t4 * rough x

/-- The min cell of the gadget of `x`. -/
noncomputable def cellMin (x : ℕ) : ℕ := V4.val (tileOf (sv x)).t1 * rough x

theorem mem_cells_val_le {τ : Tile} (hτ : τ.Good) {v : V4} (hv : v ∈ τ.cells) :
    V4.val τ.t1 ≤ V4.val v ∧ V4.val v ≤ V4.val τ.t4 := by
  obtain ⟨-, h12, h23, h34, -⟩ := hτ
  simp only [Tile.cells, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> constructor <;> omega

theorem cellMin_le {x : ℕ} (hx : 0 < x) : cellMin x ≤ x := by
  have h := mem_cells_val_le (tileOf_good (sv x)) (mem_tileOf (sv x))
  calc cellMin x = V4.val (tileOf (sv x)).t1 * rough x := rfl
    _ ≤ V4.val (sv x) * rough x := Nat.mul_le_mul_right _ h.1
    _ = x := val_sv_mul_rough hx

theorem le_cellMax {x : ℕ} (hx : 0 < x) : x ≤ cellMax x := by
  have h := mem_cells_val_le (tileOf_good (sv x)) (mem_tileOf (sv x))
  calc x = V4.val (sv x) * rough x := (val_sv_mul_rough hx).symm
    _ ≤ V4.val (tileOf (sv x)).t4 * rough x := Nat.mul_le_mul_right _ h.2

theorem cellMax_le_six_cellMin (x : ℕ) : cellMax x ≤ 6 * cellMin x := by
  have := (tileOf_good (sv x)).2.2.2.2
  simp only [cellMax, cellMin]
  calc V4.val (tileOf (sv x)).t4 * rough x ≤ 6 * V4.val (tileOf (sv x)).t1 * rough x :=
        Nat.mul_le_mul_right _ this
    _ = _ := by ring

theorem cellMax_le_six {x : ℕ} (hx : 0 < x) : cellMax x ≤ 6 * x :=
  (cellMax_le_six_cellMin x).trans (Nat.mul_le_mul_left _ (cellMin_le hx))

/-- The cells of a gadget: `val tᵢ · k`. -/
def gadgetCells (τ : Tile) (k : ℕ) : List ℕ := τ.cells.map (fun v => V4.val v * k)

/-- A cell of the gadget of `x` has the same gadget. -/
theorem gadget_of_cell {x y : ℕ} (hx : 0 < x) (hy : y ∈ gadgetCells (tileOf (sv x)) (rough x)) :
    tileOf (sv y) = tileOf (sv x) ∧ rough y = rough x := by
  simp only [gadgetCells, List.mem_map] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨h1, h2⟩ := sv_rough_of_eq (rough_coprime hx) (rfl : V4.val v * rough x = _)
  rw [h1, h2]
  exact ⟨tileOf_of_mem hv, rfl⟩

theorem cellMax_of_cell {x y : ℕ} (hx : 0 < x) (hy : y ∈ gadgetCells (tileOf (sv x)) (rough x)) :
    cellMax y = cellMax x := by
  obtain ⟨h1, h2⟩ := gadget_of_cell hx hy
  simp only [cellMax, h1, h2]

theorem mem_gadgetCells_self {x : ℕ} (hx : 0 < x) : x ∈ gadgetCells (tileOf (sv x)) (rough x) := by
  simp only [gadgetCells, List.mem_map]
  exact ⟨sv x, mem_tileOf (sv x), val_sv_mul_rough hx⟩

/-- (B2): a non-base element below `A` lies in `(A/6, A]`. -/
theorem nonbase_gt {A x : ℕ} (hx : 0 < x) (hE : A < cellMax x) : A < 6 * x :=
  lt_of_lt_of_le hE (cellMax_le_six hx)

end PowerProducts

namespace PowerProducts

/-! ## Counting: fibers of the smooth part -/

/-- The numbers `x ∈ [1, A]` with smooth part `v` correspond to the 7-rough `k ≤ A / val v`. -/
theorem card_fiber_sv (A : ℕ) (v : V4) :
    ((Finset.Icc 1 A).filter (fun x => sv x = v)).card = roughCount (A / V4.val v) := by
  rw [roughCount_eq_card]
  have hv := V4.val_pos v
  refine Finset.card_bij (fun x _ => rough x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hx0 : 0 < x := by omega
    have e := val_sv_mul_rough hx0
    rw [h3] at e
    refine ⟨⟨rough_pos hx0, ?_⟩, rough_coprime hx0⟩
    rw [Nat.le_div_iff_mul_le hv]; rw [mul_comm]; omega
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
    have ex := val_sv_mul_rough (show 0 < x by omega)
    have ey := val_sv_mul_rough (show 0 < y by omega)
    rw [hx.2] at ex; rw [hy.2] at ey
    rw [← ex, ← ey, hxy]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨h1, h2⟩, hc⟩ := hk
    refine ⟨V4.val v * k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      have := (Nat.le_div_iff_mul_le hv).1 h2
      refine ⟨⟨Nat.mul_pos hv h1, by rw [mul_comm]; exact this⟩, ?_⟩
      exact (sv_rough_of_eq hc rfl).1
    · exact (sv_rough_of_eq hc rfl).2

/-- `G(A)`: the number of gadgets with max cell ≤ A (a cell is the max cell of its gadget iff its
smooth part is the top `t4` of its tile). -/
noncomputable def gadgetCount (A : ℕ) : ℕ :=
  ((Finset.Icc 1 A).filter (fun x => (tileOf (sv x)).t4 = sv x)).card

/-- **Capacity lower bound.** For any finite set `L` of tile tops,
`G(A) ≥ Σ_{v ∈ L} Φ(⌊A / val v⌋)`. -/
theorem gadgetCount_ge (A : ℕ) (L : Finset V4) (hL : ∀ v ∈ L, (tileOf v).t4 = v) :
    ∑ v ∈ L, roughCount (A / V4.val v) ≤ gadgetCount A := by
  set s := (Finset.Icc 1 A).filter (fun x => sv x ∈ L) with hs
  have h1 : s.card = ∑ v ∈ L, (s.filter (fun x => sv x = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => (Finset.mem_filter.1 hx).2)
  have h2 : ∀ v ∈ L, (s.filter (fun x => sv x = v)) = (Finset.Icc 1 A).filter (fun x => sv x = v) := by
    intro v hv
    ext x
    simp only [hs, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h' ▸ hv⟩, h'⟩
  have h3 : s ⊆ (Finset.Icc 1 A).filter (fun x => (tileOf (sv x)).t4 = sv x) := by
    intro x hx
    simp only [hs, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hL _ hx.2⟩
  calc ∑ v ∈ L, roughCount (A / V4.val v)
      = ∑ v ∈ L, (s.filter (fun x => sv x = v)).card := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [h2 v hv, card_fiber_sv]
    _ = s.card := h1.symm
    _ ≤ gadgetCount A := Finset.card_le_card h3

/-- `Φ(⌊A/m⌋) ≥ 8A/(35m) − 61/35`. -/
theorem roughCount_div_ge (A m : ℕ) (hm : 0 < m) :
    (8 * (A : ℚ) / (35 * m) - 61 / 35) ≤ (roughCount (A / m) : ℚ) := by
  have h1 := (roughCount_bound (A / m)).1
  have h2 : (A : ℚ) / m - 1 ≤ ((A / m : ℕ) : ℚ) := by
    have := Nat.lt_div_mul_add (a := A) hm
    have hq : (A : ℚ) < ((A / m : ℕ) : ℚ) * m + m := by exact_mod_cast this
    have hm' : (0 : ℚ) < m := by exact_mod_cast hm
    rw [div_sub_one hm'.ne', div_le_iff₀ hm']; linarith
  have h1' : (8 : ℚ) * ((A / m : ℕ) : ℚ) ≤ 35 * (roughCount (A / m) : ℚ) + 53 := by exact_mod_cast h1
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have : 8 * (A : ℚ) / (35 * m) = 8 / 35 * ((A : ℚ) / m) := by field_simp
  rw [this]; nlinarith

/-- Tile tops: `v` is the max cell vector of its own tile. -/
def IsTop (v : V4) : Bool := decide ((tileOf v).t4 = v)

/-- **(B3) in linear form.** For a duplicate-free list `L` of tile tops,
`G(A) ≥ (8A/35)·Σ_{v∈L} 1/val v − (61/35)·|L|`. -/
theorem gadgetCount_linear (L : List V4) (hnd : L.Nodup) (htop : L.all IsTop = true) (A : ℕ) :
    8 * (A : ℚ) / 35 * (L.map (fun v => (1 : ℚ) / V4.val v)).sum - 61 / 35 * L.length ≤
      (gadgetCount A : ℚ) := by
  have hL : ∀ v ∈ L.toFinset, (tileOf v).t4 = v := by
    intro v hv
    have := List.all_eq_true.1 htop v (List.mem_toFinset.1 hv)
    simpa [IsTop] using this
  have hge := gadgetCount_ge A L.toFinset hL
  have hge' : ((∑ v ∈ L.toFinset, roughCount (A / V4.val v) : ℕ) : ℚ) ≤ gadgetCount A := by
    exact_mod_cast hge
  rw [List.sum_toFinset _ hnd] at hge'
  push_cast at hge'
  refine le_trans ?_ hge'
  clear hge hge' hL htop
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h := roughCount_div_ge A (V4.val v) (V4.val_pos v)
    have ih' := ih (List.nodup_cons.1 hnd).2
    have : 8 * (A : ℚ) / (35 * V4.val v) = 8 * (A : ℚ) / 35 * (1 / V4.val v) := by
      have : (0 : ℚ) < V4.val v := by exact_mod_cast V4.val_pos v
      field_simp
    nlinarith

end PowerProducts
