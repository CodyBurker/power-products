import PowerProducts.Base
import PowerProducts.AbsorbAll

/-!
# Gadget counts by tile (M1, `research/asymptotic_proof.md` §5)

For a tile top `v` (`(tileOf v).t4 = v`), the non-core gadgets of tile `tileOf v` with max cell
≤ A number at least `Φ(⌊A / val v⌋) − 1` (`tile_count_ge`).
-/

namespace PowerProducts

open Classical in
theorem tile_count_ge (r A : ℕ) (v : V4) (hv : (tileOf v).t4 = v) :
    roughCount (A / V4.val v) ≤
      ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧
        tileOf (sv x) = tileOf v)).card + 1 := by
  classical
  have h := card_fiber_sv A v
  rw [← h]
  have hsub : ((Finset.Icc 1 A).filter (fun x => sv x = v)) ⊆
      insert (V4.val v) ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧
        tileOf (sv x) = tileOf v)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    by_cases h6 : x = V4.val v
    · simp [h6]
    · apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨h1, h2⟩, by simp only [topCell, h3, hv], ?_, by rw [h3]⟩
      rintro ⟨hk, -⟩
      apply h6
      have := val_sv_mul_rough (show 0 < x by omega)
      rw [h3, hk, mul_one] at this
      exact this.symm
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)


theorem typ_eq_of {τ : Tile} {U V : Fin 4 → ℤ}
    (h : ∀ i, V4.toZ τ.t2 i - V4.toZ τ.t1 i = U i ∧ V4.toZ τ.t3 i - V4.toZ τ.t1 i = V i) :
    τ.typ = (U, V) := by
  simp only [Tile.typ, Prod.mk.injEq]
  exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩

theorem t0Tile_typ (b : V4) : (t0Tile b).typ = typAB1 := by
  apply typ_eq_of
  intro i
  fin_cases i <;> simp [t0Tile, V4.toZ, basisVec]

theorem tile6 : (tileOf (1, 1, 0, 0)).t4 = (1, 1, 0, 0) ∧ (tileOf (1, 1, 0, 0)).typ = typAB1 := by
  refine ⟨by decide +kernel, ?_⟩
  have : tileOf (1, 1, 0, 0) = ⟨(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)⟩ := by
    decide +kernel
  rw [this]; apply typ_eq_of; intro i
  fin_cases i <;> simp [V4.toZ, basisVec]

theorem tile10 : (tileOf (1, 0, 1, 0)).t4 = (1, 0, 1, 0) ∧ (tileOf (1, 0, 1, 0)).typ = typAB2 := by
  refine ⟨by decide +kernel, ?_⟩
  have : tileOf (1, 0, 1, 0) = ⟨(2, 0, 0, 0), (0, 0, 1, 0), (3, 0, 0, 0), (1, 0, 1, 0)⟩ := by
    decide +kernel
  rw [this]; apply typ_eq_of; intro i
  fin_cases i <;> simp [V4.toZ, basisVec]

theorem tile18 : (tileOf (1, 2, 0, 0)).t4 = (1, 2, 0, 0) ∧ (tileOf (1, 2, 0, 0)).typ = typAB3 := by
  refine ⟨by decide +kernel, ?_⟩
  have : tileOf (1, 2, 0, 0) = ⟨(0, 0, 0, 1), (0, 2, 0, 0), (1, 0, 0, 1), (1, 2, 0, 0)⟩ := by
    decide +kernel
  rw [this]; apply typ_eq_of; intro i
  fin_cases i <;> simp [V4.toZ, basisVec]

theorem tile32 : (tileOf (5, 0, 0, 0)).t4 = (5, 0, 0, 0) ∧ (tileOf (5, 0, 0, 0)).typ = typStar := by
  refine ⟨by decide +kernel, ?_⟩
  have : tileOf (5, 0, 0, 0) = ⟨(0, 1, 0, 1), (3, 1, 0, 0), (2, 0, 0, 1), (5, 0, 0, 0)⟩ := by
    decide +kernel
  rw [this]; apply typ_eq_of; intro i
  fin_cases i <;> simp [V4.toZ]


/-- The set of gadget types. -/
def tyAll : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ)) := insert typAB1 (fixedTiles.map Tile.typ).toFinset

theorem tyAll_card : tyAll.card ≤ fixedTiles.length + 1 :=
  (Finset.card_insert_le _ _).trans (by
    have := List.toFinset_card_le (fixedTiles.map Tile.typ); simpa using this)

theorem fixed_typ_bound : ∀ τ ∈ fixedTiles, ∀ i, |τ.typ.1 i| ≤ 10 ∧ |τ.typ.2 i| ≤ 10 := by
  decide +kernel

theorem typ_mem_of {τ : Tile} (h : τ ∈ fixedTiles ∨ ∃ b, τ = t0Tile b) :
    τ.typ ∈ tyAll ∧ ∀ i, |τ.typ.1 i| ≤ 10 ∧ |τ.typ.2 i| ≤ 10 := by
  rcases h with h | ⟨b, rfl⟩
  · exact ⟨Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map_of_mem h)),
      fixed_typ_bound τ h⟩
  · rw [t0Tile_typ]
    refine ⟨Finset.mem_insert_self _ _, fun i => ?_⟩
    fin_cases i <;> simp [typAB1, basisVec]

end PowerProducts
