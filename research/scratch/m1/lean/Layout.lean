import PowerProducts.Base
import PowerProducts.ClassDecomp
import PowerProducts.Orient

namespace PowerProducts

/-! ## Part 1: the core numbers -/

theorem fixedTiles_spec {τ : Tile} (hτ : τ ∈ fixedTiles) :
    τ.Good ∧ ∀ w ∈ τ.cells, tileOf w = τ := by
  have h1 := fixedOK_true
  simp only [fixedOK, Bool.and_eq_true, List.all_eq_true] at h1
  have := h1.1 τ hτ
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨this.1, fun w hw => (this.2 w hw).2⟩

theorem tileOf_cases (v : V4) : tileOf v ∈ fixedTiles ∨ ∃ b, tileOf v = t0Tile b := by
  unfold tileOf
  split_ifs
  · cases hf : fixedTiles.find? (fun τ => decide (v ∈ τ.cells)) with
    | none => exact Or.inr ⟨_, rfl⟩
    | some τ => exact Or.inl (List.mem_of_find?_eq_some hf)
  · exact Or.inr ⟨_, rfl⟩

/-- The small core numbers: the cells of the first `coreT r` fixed tiles. -/
def coreSmall (r : ℕ) : List ℕ := ((fixedTiles.take (coreT r)).flatMap Tile.cells).map V4.val

theorem rough_zero : rough 0 = 0 := by simp [rough]

theorem coreCell_iff {r x : ℕ} : coreCell r x ↔ x ∈ coreSmall r := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | h
      · rw [rough_zero] at h1; omega
      · exact h
    have e := val_sv_mul_rough hx
    rw [h1, mul_one] at e
    simp only [coreSmall, List.mem_map, List.mem_flatMap]
    exact ⟨sv x, ⟨_, h2, mem_tileOf _⟩, e⟩
  · intro h
    simp only [coreSmall, List.mem_map, List.mem_flatMap] at h
    obtain ⟨w, ⟨τ, hτ, hw⟩, rfl⟩ := h
    obtain ⟨h1, h2⟩ := sv_rough_of_eq (x := V4.val w) (v := w) (k := 1)
      (Nat.coprime_one_left _) (by rw [mul_one])
    refine ⟨h2, ?_⟩
    rw [h1, (fixedTiles_spec (List.mem_of_mem_take hτ)).2 w hw]
    exact hτ

theorem coreT_cases (r : ℕ) : coreT r = 2 ∨ coreT r = 3 ∨ coreT r = 4 := by
  match r with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | r + 3 => right; right; rfl

theorem coreSmall_facts (r : ℕ) : (coreSmall r).Nodup ∧ (coreSmall r).length ≤ 16 ∧
    (∀ x ∈ coreSmall r, 0 < x ∧ x ≤ 20) ∧
    ∀ τ ∈ fixedTiles.take (coreT r), V4.val τ.t4 ≤ 20 := by
  unfold coreSmall
  rcases coreT_cases r with h | h | h <;> rw [h] <;> decide +kernel

theorem coreCell_cellMax {r x : ℕ} (h : coreCell r x) : 0 < x ∧ x ≤ 20 ∧ cellMax x ≤ 20 := by
  have hm := coreCell_iff.1 h
  obtain ⟨-, -, h3, h4⟩ := coreSmall_facts r
  refine ⟨(h3 x hm).1, (h3 x hm).2, ?_⟩
  simp only [cellMax, h.1, mul_one]
  exact h4 _ h.2

/-- Symbolic core numbers: `inl a` is the constant `a`, `inr d` is `N − d`. -/
def symOf (c : CoreEntry) : List (ℕ ⊕ ℕ) :=
  [Sum.inl (V4.val c.v), if c.top then Sum.inr c.d else Sum.inl c.d]

def evalS (N : ℕ) : ℕ ⊕ ℕ → ℕ
  | Sum.inl a => a
  | Sum.inr d => N - d

theorem flattenPairs_core (N : ℕ) (l : List CoreEntry) :
    flattenPairs (l.map (CoreEntry.pair N)) = (l.flatMap symOf).map (evalS N) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, CoreEntry.pair, flattenPairs_cons, ih, List.flatMap_cons, symOf,
      List.map_append, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    congr 2
    simp only [CoreEntry.exp]
    split_ifs <;> rfl

theorem core_sym_perm (r : ℕ) :
    ((coreL r ++ coreR r).flatMap symOf).Perm
      ((coreSmall r).map Sum.inl ++ (List.range (coreJ r)).map Sum.inr) := by
  match r with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | r + 3 => exact (by decide +kernel : ((coreL 3 ++ coreR 3).flatMap symOf).Perm
      ((coreSmall 3).map Sum.inl ++ (List.range (coreJ 3)).map Sum.inr))

theorem core_perm (r N : ℕ) :
    (flattenPairs ((coreL r).map (CoreEntry.pair N) ++ (coreR r).map (CoreEntry.pair N))).Perm
      (coreSmall r ++ (List.range (coreJ r)).map (fun d => N - d)) := by
  rw [← List.map_append, flattenPairs_core]
  have := (core_sym_perm r).map (evalS N)
  refine this.trans ?_
  simp only [List.map_append, List.map_map]
  apply List.Perm.of_eq
  congr 1
  · conv_rhs => rw [← List.map_id (coreSmall r)]
    rfl

theorem coreJ_le (r : ℕ) : coreJ r ≤ 10 := by
  match r with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | r + 3 => exact (by decide : coreJ 3 ≤ 10)

theorem core_length {r : ℕ} (hr : r < 4) :
    2 * ((coreL r).length + (coreR r).length) = (coreSmall r).length + coreJ r ∧
    (r + 4 * 4 - ((coreL r).length + (coreR r).length)) % 4 = 0 ∧
    (coreL r).length + (coreR r).length ≤ 13 := by
  interval_cases r <;> decide +kernel

/-! ## Part 2: gadgets from a list of top cells -/

/-- The gadget of `x`. -/
noncomputable def gadOf (x : ℕ) : Tile × ℕ := (tileOf (sv x), rough x)

theorem gadNums_eq (τ : Tile) (k : ℕ) : gadNums τ k = gadgetCells τ k := rfl

theorem mem_cells_of_tops {T : List ℕ} (hT : ∀ t ∈ T, 0 < t ∧ topCell t) {y : ℕ} :
    y ∈ (T.map gadOf).flatMap (fun g => gadNums g.1 g.2) ↔ 0 < y ∧ cellMax y ∈ T := by
  rw [List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hy⟩
    obtain ⟨t0, htop⟩ := hT t ht
    have hy' : y ∈ gadgetCells (tileOf (sv t)) (rough t) := hy
    have hy0 : 0 < y := by
      simp only [gadgetCells, List.mem_map] at hy'
      obtain ⟨v, -, rfl⟩ := hy'
      exact Nat.mul_pos (V4.val_pos v) (rough_pos t0)
    refine ⟨hy0, ?_⟩
    rw [cellMax_of_cell t0 hy', (topCell_iff t0).1 htop]
    exact ht
  · rintro ⟨hy0, hm⟩
    refine ⟨cellMax y, hm, ?_⟩
    obtain ⟨g1, g2⟩ := gadget_of_cell hy0 (cellMax_mem_cells hy0)
    show y ∈ gadgetCells (tileOf (sv (cellMax y))) (rough (cellMax y))
    rw [g1, g2]
    exact mem_gadgetCells_self hy0

theorem nodup_cells_of_tops {T : List ℕ} (hT : ∀ t ∈ T, 0 < t ∧ topCell t) (hnd : T.Nodup) :
    ((T.map gadOf).flatMap (fun g => gadNums g.1 g.2)).Nodup := by
  rw [List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun t ht => gadgetCells_nodup _ (tileOf_good _) (rough_pos (hT t ht).1), ?_⟩
  refine hnd.pairwise_of_forall_ne ?_
  intro s hs t ht hst
  rw [Function.onFun, List.disjoint_left]
  intro y hys hyt
  have hys' : y ∈ gadgetCells (tileOf (sv s)) (rough s) := hys
  have hyt' : y ∈ gadgetCells (tileOf (sv t)) (rough t) := hyt
  obtain ⟨s0, stop⟩ := hT s hs
  obtain ⟨t0, ttop⟩ := hT t ht
  have e1 := cellMax_of_cell s0 hys'
  have e2 := cellMax_of_cell t0 hyt'
  rw [(topCell_iff s0).1 stop] at e1
  rw [(topCell_iff t0).1 ttop] at e2
  exact hst (e1.symm.trans e2)

open Classical in
/-- The non-core top cells `≤ A`, in increasing order. -/
noncomputable def topList (r A : ℕ) : List ℕ :=
  ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x)).sort (· ≤ ·)

theorem mem_topList {r A x : ℕ} : x ∈ topList r A ↔ 1 ≤ x ∧ x ≤ A ∧ topCell x ∧ ¬ coreCell r x := by
  classical
  simp only [topList, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem topList_nodup (r A : ℕ) : (topList r A).Nodup := by
  classical
  exact Finset.sort_nodup _ _

theorem topList_length (r A : ℕ) : (topList r A).length = gcount r A := by
  classical
  simp only [topList, Finset.length_sort, gcount]

open Classical in
theorem topList_countP (r A : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (topList r A).countP (fun x => decide (p x)) =
      ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ p x)).card := by
  classical
  have h1 : (topList r A).countP (fun x => decide (p x)) =
      ((topList r A).filter (fun x => decide (p x))).length := List.countP_eq_length_filter
  rw [h1]
  have hnd : ((topList r A).filter (fun x => decide (p x))).Nodup := (topList_nodup r A).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply congrArg Finset.card
  ext x
  simp only [List.mem_toFinset, List.mem_filter, mem_topList, Finset.mem_filter, Finset.mem_Icc,
    decide_eq_true_eq]
  tauto

/-- Cells of the gadgets of the filtered top list. -/
theorem mem_base_cells {r A : ℕ} (q : ℕ → Bool) {y : ℕ} :
    y ∈ (((topList r A).filter q).map gadOf).flatMap (fun g => gadNums g.1 g.2) ↔
      0 < y ∧ cellMax y ≤ A ∧ ¬ coreCell r y ∧ q (cellMax y) = true := by
  rw [mem_cells_of_tops (fun t ht => by
    obtain ⟨h1, -⟩ := List.mem_filter.1 ht
    obtain ⟨a, -, c, -⟩ := mem_topList.1 h1
    exact ⟨a, c⟩)]
  rw [List.mem_filter, mem_topList]
  constructor
  · rintro ⟨hy, ⟨-, h2, -, h4⟩, h5⟩
    exact ⟨hy, h2, by rwa [coreCell_of_cell hy (cellMax_mem_cells hy)] at h4, h5⟩
  · rintro ⟨hy, h2, h4, h5⟩
    refine ⟨hy, ⟨cellMax_pos hy, h2, (topCell_iff (cellMax_pos hy)).2 (topCell_cellMax hy), ?_⟩, h5⟩
    rwa [coreCell_of_cell hy (cellMax_mem_cells hy)]

theorem base_cells_nodup {r A : ℕ} (q : ℕ → Bool) :
    ((((topList r A).filter q).map gadOf).flatMap (fun g => gadNums g.1 g.2)).Nodup :=
  nodup_cells_of_tops (fun t ht => by
    obtain ⟨h1, -⟩ := List.mem_filter.1 ht
    obtain ⟨a, -, c, -⟩ := mem_topList.1 h1
    exact ⟨a, c⟩) ((topList_nodup r A).filter _)

/-- The cells of the gadget of a top cell `A`. -/
theorem mem_gadget_top {A y : ℕ} (hA : 0 < A) (htop : topCell A) :
    y ∈ gadNums (tileOf (sv A)) (rough A) ↔ 0 < y ∧ cellMax y = A := by
  rw [gadNums_eq]
  constructor
  · intro hy
    have hy0 : 0 < y := by
      simp only [gadgetCells, List.mem_map] at hy
      obtain ⟨v, -, rfl⟩ := hy
      exact Nat.mul_pos (V4.val_pos v) (rough_pos hA)
    exact ⟨hy0, (cellMax_of_cell hA hy).trans ((topCell_iff hA).1 htop)⟩
  · rintro ⟨hy0, hm⟩
    obtain ⟨g1, g2⟩ := gadget_of_cell hy0 (cellMax_mem_cells hy0)
    rw [hm] at g1 g2
    rw [g1, g2]
    exact mem_gadgetCells_self hy0

end PowerProducts
