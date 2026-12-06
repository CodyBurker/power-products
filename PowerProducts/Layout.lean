import PowerProducts.Base
import PowerProducts.ClassDecomp
import PowerProducts.Orient

/-!
# Lemma B: the base layout with the parity swap (`research/asymptotic_proof.md` §1)

For `n ≥ 42000`, `r = n mod 4`, `G = (n − c_r)/4` and `A = selA r G`, `layout` gives the gadget
list `gads` (the non-core gadgets of max cell ≤ A, up to the parity swap), the swap lists `Del`
(cells of the new gadget g′) and `Add` (cells of the removed gadget g_G with max cell A), and the
exponent list `E = (class runs \ Del) ++ Add ++ ((A, N − j] \ Del)` such that
core numbers ++ gadget cells ++ `E` is a permutation of `[1, N]`, `#odd(E)` is even, and the size
relations `A + 200 < N − j`, `103 A ≤ 100 (N − j)`, `N ≤ 2A + 26` hold.

Parts: 1 core numbers (`core_perm`, `coreCell_iff`), 2 gadgets of top cells, 3 the swap gadget,
4 the partition (`layout_perm`), 5 parity, 6 sizes (`gcount_linear`), 7 assembly.
-/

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

/-! ## Part 3: the swap gadget -/

/-- `{1, 2, 3, 6}` and `{4, 5, 8, 10}`. -/
def tauA : Tile := ⟨(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)⟩
def tauB : Tile := ⟨(2, 0, 0, 0), (0, 0, 1, 0), (3, 0, 0, 0), (1, 0, 1, 0)⟩

theorem tauAB_facts : tauA ∈ fixedTiles ∧ tauB ∈ fixedTiles ∧ tauA.Good ∧ tauB.Good ∧
    V4.val tauA.t4 = 6 ∧ V4.val tauB.t4 = 10 := by decide +kernel

theorem coprime_odd {k : ℕ} (hk : Nat.Coprime k 210) : k % 2 = 1 := by
  have := ((coprime_210_iff k).1 hk).1
  omega

/-- The least rough number above `y`. -/
theorem next_rough {y : ℕ} (hy : 1 ≤ y) :
    y < rho (roughCount y) ∧ rho (roughCount y) ≤ y + 10 := by
  have h1 := roughCount_rho (roughCount y)
  have hpos : 1 ≤ roughCount y := by
    have := roughCount_mono hy
    simpa [roughCount] using this
  constructor
  · by_contra hc
    have := roughCount_mono (not_lt.1 hc)
    omega
  · have h2 : rho (roughCount y - 1) ≤ y := by
      rw [rough_le_iff (rho_coprime _), roughCount_rho]; omega
    have h3 := rho_gap (roughCount y - 1)
    rw [Nat.sub_add_cancel hpos] at h3
    omega

/-- The swap multiplier for the tile `τ` (top value `m`): the least rough `k` with `m k > A`. -/
noncomputable def swapK (τ : Tile) (A : ℕ) : ℕ := rho (roughCount (A / V4.val τ.t4))

theorem swap_facts {τ : Tile} (hτ : τ = tauA ∨ τ = tauB) {A r : ℕ} (hA : 10 ≤ A) :
    Nat.Coprime (swapK τ A) 210 ∧ 1 < swapK τ A ∧ τ ∈ fixedTiles ∧ τ.Good ∧
    (gadNums τ (swapK τ A)).Nodup ∧
    ∀ y ∈ gadNums τ (swapK τ A), 0 < y ∧ A < 10 * y ∧ y ≤ A + 100 ∧ A < cellMax y ∧
      ¬ coreCell r y := by
  obtain ⟨hAm, hBm, hAg, hBg, hA6, hB10⟩ := tauAB_facts
  have hm : (V4.val τ.t4 = 6 ∨ V4.val τ.t4 = 10) ∧ τ ∈ fixedTiles ∧ τ.Good ∧
      ∀ w ∈ τ.cells, V4.val τ.t4 ≤ 10 * V4.val w := by
    rcases hτ with rfl | rfl
    · exact ⟨Or.inl hA6, hAm, hAg, by decide +kernel⟩
    · exact ⟨Or.inr hB10, hBm, hBg, by decide +kernel⟩
  obtain ⟨hm, hfix, hgood, hlow⟩ := hm
  set m := V4.val τ.t4 with hmdef
  set k := swapK τ A with hkdef
  have hk1 : 1 ≤ A / m := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  obtain ⟨hk2, hk3⟩ : A / m < k ∧ k ≤ A / m + 10 := next_rough hk1
  have hkc : Nat.Coprime k 210 := rho_coprime _
  have hk2' : A < m * k := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < m by omega)).1 hk2
    rw [mul_comm]; exact this
  have hk3' : m * k ≤ A + 100 := by
    have h1 : m * k ≤ m * (A / m + 10) := Nat.mul_le_mul_left _ hk3
    have h2 : m * (A / m) ≤ A := Nat.mul_div_le A m
    rcases hm with h | h <;> rw [h] at h1 h2 ⊢ <;> omega
  have hkpos : 0 < k := by omega
  refine ⟨hkc, by omega, hfix, hgood, gadgetCells_nodup τ hgood hkpos, ?_⟩
  intro y hy
  have hy' : y ∈ gadgetCells τ k := hy
  simp only [gadgetCells, List.mem_map] at hy'
  obtain ⟨w, hw, rfl⟩ := hy'
  obtain ⟨e1, e2⟩ := sv_rough_of_eq (x := V4.val w * k) hkc rfl
  have hwle := (mem_cells_val_le hgood hw).2
  have hlw := hlow w hw
  have hcm : cellMax (V4.val w * k) = m * k := by
    rw [cellMax, e1, e2, (fixedTiles_spec hfix).2 w hw]
  have hw0 := V4.val_pos w
  refine ⟨Nat.mul_pos hw0 hkpos, ?_, ?_, by rw [hcm]; exact hk2', ?_⟩
  · have : m * k ≤ 10 * V4.val w * k := Nat.mul_le_mul_right _ hlw
    rw [mul_assoc] at this; omega
  · have : V4.val w * k ≤ m * k := Nat.mul_le_mul_right _ hwle
    omega
  · rintro ⟨h1, -⟩
    rw [e2] at h1; omega

theorem odd_count_tauA {k : ℕ} (hk : k % 2 = 1) :
    (gadNums tauA k).countP (fun x => x % 2 = 1) = 2 := by
  have : gadNums tauA k = [k, 2 * k, 3 * k, 6 * k] := by
    simp [gadNums, tauA, Tile.cells, V4.val]
  rw [this]
  simp only [List.countP_cons, List.countP_nil]
  have h2 : (2 * k) % 2 = 0 := by omega
  have h3 : (3 * k) % 2 = 1 := by omega
  have h6 : (6 * k) % 2 = 0 := by omega
  simp [hk, h2, h3, h6]

theorem odd_count_tauB {k : ℕ} (hk : k % 2 = 1) :
    (gadNums tauB k).countP (fun x => x % 2 = 1) = 1 := by
  have : gadNums tauB k = [4 * k, 5 * k, 8 * k, 10 * k] := by
    simp [gadNums, tauB, Tile.cells, V4.val]
  rw [this]
  simp only [List.countP_cons, List.countP_nil]
  have h4 : (4 * k) % 2 = 0 := by omega
  have h5 : (5 * k) % 2 = 1 := by omega
  have h8 : (8 * k) % 2 = 0 := by omega
  have h10 : (10 * k) % 2 = 0 := by omega
  simp [h4, h5, h8, h10]

/-! ## Part 4: the partition -/

theorem count_logic (x cm A N j : ℕ) (c D sw : Prop) [Decidable c] [Decidable D] [Decidable sw]
    (h1 : 0 < x → x ≤ cm) (hc : c → 0 < x ∧ x ≤ 20 ∧ cm ≤ 20)
    (hD : D → 0 < x ∧ x ≤ A + 100 ∧ A < cm ∧ ¬ c) (hA : 20 < A) (hN : A + 100 < N - j)
    (hj : j ≤ N) :
    ((if c then 1 else 0) + (if N - j < x ∧ x ≤ N then 1 else 0)) +
      ((if 0 < x ∧ cm ≤ A ∧ ¬ c ∧ ¬ (sw ∧ cm = A) then 1 else 0) + (if D then 1 else 0)) +
      ((if 0 < x ∧ x ≤ A ∧ A < cm ∧ ¬ D then 1 else 0) + (if 0 < x ∧ sw ∧ cm = A then 1 else 0) +
        (if A < x ∧ x ≤ N - j ∧ ¬ D then 1 else 0)) =
      if 1 ≤ x ∧ x < 1 + N then 1 else 0 := by
  by_cases hc' : c
  · obtain ⟨a, b, d⟩ := hc hc'
    have hD' : ¬ D := fun h => (hD h).2.2.2 hc'
    simp only [hc', hD', ite_true, ite_false, not_true, false_and, and_false, not_false_eq_true,
      and_true]
    split_ifs <;> omega
  · by_cases hD' : D
    · obtain ⟨a, b, d, -⟩ := hD hD'
      simp only [hc', hD', ite_true, ite_false, not_true, false_and, and_false, not_false_eq_true,
        and_true, true_and]
      split_ifs <;> omega
    · simp only [hc', hD', ite_true, ite_false, not_true, false_and, and_false, not_false_eq_true,
        and_true, true_and]
      by_cases hs : sw
      · simp only [hs, true_and, not_true, and_false, false_and, ite_false]
        split_ifs <;> omega
      · simp only [hs, false_and, and_false, ite_false, not_false_eq_true, and_true]
        split_ifs <;> omega

theorem count_ite {l : List ℕ} (h : l.Nodup) {x : ℕ} {P : Prop} [Decidable P] (hP : x ∈ l ↔ P) :
    l.count x = if P then 1 else 0 := by
  rw [h.count]
  by_cases hp : P
  · rw [if_pos hp, if_pos (hP.2 hp)]
  · rw [if_neg hp, if_neg (fun h => hp (hP.1 h))]

theorem tops_nodup_mem {N j x : ℕ} (hj : j ≤ N) :
    ((List.range j).map (fun d => N - d)).Nodup ∧
    (x ∈ (List.range j).map (fun d => N - d) ↔ N - j < x ∧ x ≤ N) := by
  constructor
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    omega
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨d, hd, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨N - x, by omega, by omega⟩

/-- **The partition** (parametric form). -/
theorem layout_perm (r A N : ℕ) (sw : Bool) (Del Add : List ℕ) (extra : List (Tile × ℕ))
    (hA : 20 < A) (hN : A + 100 < N - coreJ r) (hj : coreJ r ≤ N)
    (hDel : Del.Nodup) (hDel' : ∀ y ∈ Del, 0 < y ∧ y ≤ A + 100 ∧ A < cellMax y ∧ ¬ coreCell r y)
    (hextra : extra.flatMap (fun g => gadNums g.1 g.2) = Del)
    (hAdd : Add.Nodup) (hAdd' : ∀ y, y ∈ Add ↔ 0 < y ∧ sw = true ∧ cellMax y = A) :
    (flattenPairs ((coreL r).map (CoreEntry.pair N) ++ (coreR r).map (CoreEntry.pair N)) ++
      (((topList r A).filter (fun t => !sw || t != A)).map gadOf ++ extra).flatMap
        (fun g => gadNums g.1 g.2) ++
      (((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (N - coreJ r - A)).filter (fun x => x ∉ Del)))).Perm
      (List.range' 1 N) := by
  classical
  rw [List.perm_iff_count]
  intro x
  set j := coreJ r
  obtain ⟨hsn, -, -, -⟩ := coreSmall_facts r
  obtain ⟨htn, htm⟩ := tops_nodup_mem (x := x) hj
  simp only [List.count_append, List.flatMap_append, hextra]
  rw [(core_perm r N).count_eq x, List.count_append]
  rw [count_ite hsn (P := coreCell r x) coreCell_iff.symm, count_ite htn htm,
    count_ite (base_cells_nodup _) (P := 0 < x ∧ (cellMax x) ≤ A ∧ ¬ coreCell r x ∧ ¬ (sw = true ∧ (cellMax x) = A))
      (by rw [mem_base_cells]; cases sw <;> simp),
    count_ite hDel (P := x ∈ Del) Iff.rfl,
    count_ite ((flatMap_classRun_nodup A).filter _) (P := 0 < x ∧ x ≤ A ∧ A < (cellMax x) ∧ ¬ x ∈ Del)
      (by rw [List.mem_filter, mem_flatMap_classRun]; simp only [decide_eq_true_eq, and_assoc]
          exact Iff.rfl),
    count_ite hAdd (P := 0 < x ∧ sw = true ∧ (cellMax x) = A) (hAdd' x),
    count_ite ((List.nodup_range' ..).filter _) (P := A < x ∧ x ≤ N - j ∧ ¬ x ∈ Del)
      (by
        rw [List.mem_filter, List.mem_range']; simp only [decide_eq_true_eq, one_mul]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨x - (A + 1), by omega, by omega⟩, h3⟩),
    count_ite List.nodup_range' (P := 1 ≤ x ∧ x < 1 + N) List.mem_range'_1]
  exact count_logic x (cellMax x) A N j (coreCell r x) (x ∈ Del) (sw = true) (le_cellMax)
    (fun h => coreCell_cellMax h) (fun h => by obtain ⟨a, b, c, d⟩ := hDel' x h; exact ⟨a, b, c, d⟩)
    hA hN hj

/-! ## Part 5: parity bookkeeping -/

theorem countP_filter_del (E1 E3 Del : List ℕ) (h1 : E1.Nodup) (h3 : E3.Nodup) (hD : Del.Nodup)
    (hdisj : ∀ y ∈ E1, y ∉ E3) (hsub : ∀ y ∈ Del, y ∈ E1 ∨ y ∈ E3) (p : ℕ → Bool) :
    (E1.filter (fun x => decide (x ∉ Del))).countP p +
      (E3.filter (fun x => decide (x ∉ Del))).countP p + Del.countP p =
      E1.countP p + E3.countP p := by
  rw [List.countP_eq_countP_filter_add E1 p (fun x => decide (x ∈ Del)),
    List.countP_eq_countP_filter_add E3 p (fun x => decide (x ∈ Del))]
  have hperm : (E1.filter (fun x => decide (x ∈ Del)) ++ E3.filter (fun x => decide (x ∈ Del))).Perm
      Del := by
    rw [List.perm_ext_iff_of_nodup _ hD]
    · intro y
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
      · intro h
        rcases hsub y h with h' | h'
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨h', h⟩
    · rw [List.nodup_append]
      refine ⟨h1.filter _, h3.filter _, ?_⟩
      intro a ha b hb hab
      subst hab
      exact hdisj a (List.mem_filter.1 ha).1 (List.mem_filter.1 hb).1
  have := hperm.countP_eq p
  rw [List.countP_append] at this
  simp only [decide_not]
  omega

/-! ## Part 6: sizes -/

theorem gadgetCount_le_gcount (r A : ℕ) : gadgetCount A ≤ gcount r A + 16 := by
  classical
  have e : gadgetCount A = ((Finset.Icc 1 A).filter (fun x => topCell x)).card := by
    unfold gadgetCount topCell; convert rfl
  have e2 : gcount r A = (((Finset.Icc 1 A).filter (fun x => topCell x)).filter
      (fun x => ¬ coreCell r x)).card := by
    simp only [gcount, Finset.filter_filter]
  rw [e, e2, ← Finset.card_filter_add_card_filter_not (p := fun x => coreCell r x)]
  have h : (((Finset.Icc 1 A).filter (fun x => topCell x)).filter (fun x => coreCell r x)).card ≤ 16 := by
    calc _ ≤ (coreSmall r).toFinset.card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter] at hx
          exact List.mem_toFinset.2 (coreCell_iff.1 hx.2)
      _ ≤ (coreSmall r).length := List.toFinset_card_le _
      _ ≤ 16 := (coreSmall_facts r).2.1
  omega

/-- `8 · gcount r A ≥ 1.04 A − 812` (from the 49 fixed-tile tops). -/
theorem gcount_linear (r A : ℕ) : 104 * (A : ℚ) - 81200 ≤ 800 * gcount r A := by
  have hL : (fixedTiles.map Tile.t4).Nodup ∧ (fixedTiles.map Tile.t4).all IsTop = true := by
    decide +kernel
  have hS : (91 : ℚ) / 160 ≤ ((fixedTiles.map Tile.t4).map (fun v => (1 : ℚ) / V4.val v)).sum := by
    norm_num [fixedTiles, V4.val]
  have h := gadgetCount_linear _ hL.1 hL.2 A
  have hlen : (fixedTiles.map Tile.t4).length = 49 := by decide
  rw [hlen] at h
  have h2 : (gadgetCount A : ℚ) ≤ gcount r A + 16 := by exact_mod_cast gadgetCount_le_gcount r A
  have hA : (0 : ℚ) ≤ A := by positivity
  have h3 : 8 * (A : ℚ) / 35 * (91 / 160) ≤
      8 * (A : ℚ) / 35 * ((fixedTiles.map Tile.t4).map (fun v => (1 : ℚ) / V4.val v)).sum :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  nlinarith

theorem baseSet_card_le (r A : ℕ) : 4 * gcount r A ≤ A := by
  classical
  rw [← card_baseSet]
  calc (baseSet r A).card ≤ (Finset.Icc 1 A).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [baseSet, Finset.mem_filter] at hx
        exact hx.1
    _ = A := by simp

theorem selA_top {r G : ℕ} (hG : 1 ≤ G) :
    1 ≤ selA r G ∧ topCell (selA r G) ∧ ¬ coreCell r (selA r G) := by
  classical
  have hsel := gcount_selA r G
  have hmin : ∀ m < selA r G, ¬ G ≤ gcount r m := fun m hm => Nat.find_min (gcount_unbounded r G) hm
  have hpos : 1 ≤ selA r G := by
    by_contra h
    have h0 : selA r G = 0 := by omega
    have : gcount r 0 = 0 := by simp [gcount]
    rw [h0, this] at hsel; omega
  obtain ⟨B, hB⟩ : ∃ B, selA r G = B + 1 := ⟨selA r G - 1, by omega⟩
  have hlt := hmin B (by omega)
  refine ⟨hpos, ?_⟩
  by_contra hc
  rw [hB] at hsel hc
  have : gcount r (B + 1) = gcount r B := by
    simp only [gcount]
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert, if_neg hc]
  omega

/-! ## Part 7: assembly -/

theorem filtered_tops (r A : ℕ) (sw : Bool) (hsw : sw = true → A ∈ topList r A) (p : ℕ → Bool) :
    (topList r A).countP p =
      ((topList r A).filter (fun t => !sw || t != A)).countP p +
        (if sw then (if p A then 1 else 0) else 0) := by
  rw [List.countP_eq_countP_filter_add (topList r A) p (fun t => !sw || t != A)]
  congr 1
  cases sw
  · simp
  · have hA := hsw rfl
    have e : (topList r A).filter (fun t => !(!true || t != A)) = [A] := by
      have : (fun t => !(!true || t != A)) = (fun t => t == A) := by
        funext t; simp [bne]
      rw [this, List.filter_beq, (topList_nodup r A).count_of_mem hA]
      rfl
    rw [e]
    simp [List.countP_cons]

theorem gadOf_good {r A t : ℕ} (ht : t ∈ topList r A) :
    ((gadOf t).1 ∈ fixedTiles ∨ ∃ b, (gadOf t).1 = t0Tile b) ∧ (gadOf t).1.Good ∧
      0 < (gadOf t).2 ∧ Nat.Coprime (gadOf t).2 210 := by
  obtain ⟨h1, -⟩ := mem_topList.1 ht
  exact ⟨tileOf_cases _, tileOf_good _, rough_pos h1, rough_coprime h1⟩

theorem length_flatMap_gadNums (l : List (Tile × ℕ)) :
    (l.flatMap (fun g => gadNums g.1 g.2)).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [gadNums, Tile.cells, List.length_map, List.length_cons, List.length_nil]
    ring

/-- The parity identity: `#odd(E) + #odd(Del) = #odd(E₀) + #odd(Add)`. -/
theorem parity_id (A N j : ℕ) (Del Add : List ℕ) (hDel : Del.Nodup)
    (hDel' : ∀ y ∈ Del, 0 < y ∧ y ≤ A + 100 ∧ A < cellMax y) (hN : A + 100 < N - j)
    (p : ℕ → Bool) :
    (((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (N - j - A)).filter (fun x => x ∉ Del))).countP p + Del.countP p =
      ((smoothList A).flatMap (classRun A)).countP p +
        (List.range' (A + 1) (N - j - A)).countP p + Add.countP p := by
  have h := countP_filter_del ((smoothList A).flatMap (classRun A))
    (List.range' (A + 1) (N - j - A)) Del (flatMap_classRun_nodup A) List.nodup_range' hDel
    (by
      intro y h1 h3
      rw [mem_flatMap_classRun] at h1
      rw [List.mem_range'] at h3
      obtain ⟨i, -, rfl⟩ := h3
      omega)
    (by
      intro y hy
      obtain ⟨h0, h1, h2⟩ := hDel' y hy
      by_cases hyA : y ≤ A
      · exact Or.inl (mem_flatMap_classRun.2 ⟨h0, hyA, h2⟩)
      · exact Or.inr (List.mem_range'.2 ⟨y - (A + 1), by omega, by omega⟩)) p
  simp only [List.countP_append]
  omega

open Classical in
/-- Generic assembly, for the unswapped (`sw = false`) and the swapped layout. -/
theorem layout_gen (n r A : ℕ) (sw : Bool) (Del Add : List ℕ) (extra : List (Tile × ℕ))
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n)
    (hA20 : 20 < A) (hAN : A + 200 < 2 * n - coreJ r) (hj : coreJ r ≤ 2 * n)
    (hAtop : sw = true → 1 ≤ A ∧ topCell A ∧ ¬ coreCell r A)
    (hDel : Del.Nodup)
    (hDel' : ∀ y ∈ Del, 0 < y ∧ A < 10 * y ∧ y ≤ A + 100 ∧ A < cellMax y ∧ ¬ coreCell r y)
    (hextra : extra.flatMap (fun g => gadNums g.1 g.2) = Del)
    (hextraL : extra.length = if sw then 1 else 0)
    (hextraG : ∀ g ∈ extra, (g.1 ∈ fixedTiles ∨ ∃ b, g.1 = t0Tile b) ∧ g.1.Good ∧ 0 < g.2 ∧
      Nat.Coprime g.2 210)
    (hAdd : Add = if sw then gadNums (tileOf (sv A)) (rough A) else []) :
    let N := 2 * n
    let cl := (coreL r).map (CoreEntry.pair N)
    let cr := (coreR r).map (CoreEntry.pair N)
    let gads := ((topList r A).filter (fun t => !sw || t != A)).map gadOf ++ extra
    let E := ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
      ((List.range' (A + 1) (N - coreJ r - A)).filter (fun x => x ∉ Del))
    prodPow cl = prodPow cr ∧
    (flattenPairs (cl ++ cr) ++ gads.flatMap (fun g => gadNums g.1 g.2) ++ E).Perm
      (List.range' 1 N) ∧
    (∀ g ∈ gads, (g.1 ∈ fixedTiles ∨ ∃ b, g.1 = t0Tile b) ∧ g.1.Good ∧ 0 < g.2 ∧
      Nat.Coprime g.2 210) ∧
    (coreL r).length + (coreR r).length + 4 * gads.length = n ∧
    E.length = 4 * gads.length ∧
    Del.length ≤ 4 ∧ Add.length ≤ 4 ∧ Del.Nodup ∧ Add.Nodup ∧
    (∀ x ∈ Add, 0 < x ∧ cellMax x = A ∧ ¬ coreCell r x ∧ A ≤ 6 * x ∧ x ≤ A) ∧
    (∀ x ∈ Add, x ∉ Del) ∧
    gads.length = gcount r A ∧
    (∀ τ, gads.countP (fun g => g.1 = τ) + 1 ≥
      ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card ∧
      gads.countP (fun g => g.1 = τ) ≤
      ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card + 1) := by
  intro N cl cr gads E
  have hswA : sw = true → A ∈ topList r A := fun h => by
    obtain ⟨a, b, c⟩ := hAtop h; exact mem_topList.2 ⟨a, le_refl _, b, c⟩
  -- Add
  have hAddM : ∀ y, y ∈ Add ↔ 0 < y ∧ sw = true ∧ cellMax y = A := by
    intro y
    cases sw
    · simp [hAdd]
    · obtain ⟨a, b, -⟩ := hAtop rfl
      simp only [hAdd, ite_true, true_and]
      exact mem_gadget_top a b
  have hAddN : Add.Nodup := by
    cases sw
    · simp [hAdd]
    · obtain ⟨a, -, -⟩ := hAtop rfl
      simp only [hAdd, ite_true]
      exact gadgetCells_nodup _ (tileOf_good _) (rough_pos a)
  have hAddL : Add.length ≤ 4 := by
    cases sw
    · simp [hAdd]
    · simp [hAdd, gadNums, Tile.cells]
  have hAddF : ∀ x ∈ Add, 0 < x ∧ cellMax x = A ∧ ¬ coreCell r x ∧ A ≤ 6 * x ∧ x ≤ A := by
    intro x hx
    obtain ⟨h0, hsw, hcm⟩ := (hAddM x).1 hx
    obtain ⟨-, -, hcA⟩ := hAtop hsw
    refine ⟨h0, hcm, ?_, ?_, ?_⟩
    · intro hcx
      obtain ⟨-, -, h20⟩ := coreCell_cellMax hcx
      omega
    · have := cellMax_le_six h0; omega
    · have := le_cellMax h0; omega
  -- lengths
  have hgl : gads.length = gcount r A := by
    have h := filtered_tops r A sw hswA (fun _ => true)
    simp only [List.countP_true] at h
    simp only [gads, List.length_append, List.length_map, hextraL]
    rw [← topList_length]
    cases sw <;> simp at h ⊢ <;> omega
  have hperm : (flattenPairs (cl ++ cr) ++ gads.flatMap (fun g => gadNums g.1 g.2) ++ E).Perm
      (List.range' 1 N) :=
    layout_perm r A N sw Del Add extra hA20 (by omega) (by omega) hDel
      (fun y hy => by obtain ⟨a, -, c, d, e⟩ := hDel' y hy; exact ⟨a, c, d, e⟩) hextra hAddN hAddM
  have hlen := hperm.length_eq
  simp only [List.length_append, length_flattenPairs, List.length_range', cl, cr, List.length_map,
    length_flatMap_gadNums] at hlen
  refine ⟨core_balanced r N (by omega), hperm, ?_, by omega, by omega, ?_, hAddL, hDel, hAddN,
    hAddF, ?_, hgl, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
      exact gadOf_good (List.mem_filter.1 ht).1
    · exact hextraG g hg
  · rw [← hextra, length_flatMap_gadNums, hextraL]
    cases sw <;> simp
  · intro x hx hxD
    obtain ⟨-, -, h1⟩ := (hAddM x).1 hx
    obtain ⟨-, -, -, h2, -⟩ := hDel' x hxD
    omega
  · intro τ
    have h := filtered_tops r A sw hswA (fun t => decide (tileOf (sv t) = τ))
    rw [topList_countP] at h
    have he : extra.countP (fun g => decide (g.1 = τ)) ≤ 1 := by
      have := List.countP_le_length (p := fun g => decide (g.1 = τ)) (l := extra)
      rw [hextraL] at this
      split_ifs at this <;> omega
    have hg : gads.countP (fun g => decide (g.1 = τ)) =
        ((topList r A).filter (fun t => !sw || t != A)).countP
          (fun t => decide (tileOf (sv t) = τ)) + extra.countP (fun g => decide (g.1 = τ)) := by
      simp only [gads, List.countP_append, List.countP_map]
      rfl
    rw [hg]
    constructor
    · split_ifs at h <;> omega
    · cases sw
      · simp only [Bool.false_eq_true, ite_false] at h; omega
      · simp only [ite_true] at h; split_ifs at h <;> omega

open Classical in
/-- **Lemma B** (base layout with the parity swap), `research/asymptotic_proof.md` §1. -/
theorem layout (n : ℕ) (hn : 42000 ≤ n) :
    ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ),
      let N := 2 * n
      let cl := (coreL r).map (CoreEntry.pair N)
      let cr := (coreR r).map (CoreEntry.pair N)
      let E := ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (N - coreJ r - A)).filter (fun x => x ∉ Del))
      r = n % 4 ∧
      prodPow cl = prodPow cr ∧
      (flattenPairs (cl ++ cr) ++ gads.flatMap (fun g => gadNums g.1 g.2) ++ E).Perm
        (List.range' 1 N) ∧
      (∀ g ∈ gads, (g.1 ∈ fixedTiles ∨ ∃ b, g.1 = t0Tile b) ∧ g.1.Good ∧ 0 < g.2 ∧
        Nat.Coprime g.2 210) ∧
      (coreL r).length + (coreR r).length + 4 * gads.length = n ∧
      E.length = 4 * gads.length ∧
      Del.length ≤ 4 ∧ Add.length ≤ 4 ∧ Del.Nodup ∧ Add.Nodup ∧
      (∀ x ∈ Add, 0 < x ∧ cellMax x = A ∧ ¬ coreCell r x ∧ A ≤ 6 * x ∧ x ≤ A) ∧
      (∀ x ∈ Add, x ∉ Del) ∧
      (∀ x ∈ Del, 0 < x ∧ A < 10 * x ∧ x ≤ A + 100 ∧ A < cellMax x ∧ ¬ coreCell r x) ∧
      (E.countP (fun x => x % 2 = 1)) % 2 = 0 ∧
      gads.length = gcount r A ∧
      (∀ τ, gads.countP (fun g => g.1 = τ) + 1 ≥
        ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card ∧
        gads.countP (fun g => g.1 = τ) ≤
        ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card + 1) ∧
      4 * gads.length ≤ A ∧ A + 200 < N - coreJ r ∧ N ≤ 2 * A + 26 ∧
      103 * A ≤ 100 * (N - coreJ r) ∧ n ≤ A + 16 := by
  set r := n % 4 with hr
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hcl, hcm, hc13⟩ := core_length hr4
  have hcore := coreSmall_facts r
  set c := (coreL r).length + (coreR r).length with hc
  set G := (n - c) / 4 with hG
  have hnG : c + 4 * G = n := by
    have : n % 4 = r := rfl
    omega
  set A := selA r G with hAdef
  have hgc : gcount r A = G := gcount_selA r G
  have h4G : 4 * G ≤ A := hgc ▸ baseSet_card_le r A
  have hG1 : 1 ≤ G := by omega
  obtain ⟨hA1, hAtop, hAcore⟩ := selA_top (r := r) hG1
  have hj := coreJ_le r
  have hlin : 104 * A ≤ 800 * G + 81200 := by
    have h := gcount_linear r A
    rw [hgc] at h
    have : ((104 * A : ℕ) : ℚ) ≤ ((800 * G + 81200 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hlinN : 103 * A ≤ 100 * (2 * n - coreJ r) := by omega
  have hAN : A + 200 < 2 * n - coreJ r := by omega
  have hNA : 2 * n ≤ 2 * A + 26 := by omega
  have hA20 : 20 < A := by omega
  -- parity of the unswapped exponent set
  let E1 := (smoothList A).flatMap (classRun A)
  let E3 := List.range' (A + 1) (2 * n - coreJ r - A)
  let odd : ℕ → Bool := fun x => decide (x % 2 = 1)
  by_cases hpar : (E1.countP odd + E3.countP odd) % 2 = 0
  · -- no swap
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      layout_gen n r A false [] [] [] (by omega) hA20 hAN (by omega) (by simp)
        List.nodup_nil (by simp) rfl rfl (by simp) rfl
    refine ⟨r, A, ((topList r A).filter (fun t => !false || t != A)).map gadOf ++ [], [], [], ?_⟩
    intro N cl cr E
    have hpi := parity_id A N (coreJ r) [] [] List.nodup_nil (by simp) (by omega) odd
    simp only [List.countP_nil, add_zero] at hpi
    refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, by simp, ?_, g12, g13,
      by omega, hAN, hNA, hlinN, by omega⟩
    show (E.countP odd) % 2 = 0
    rw [hpi]; exact hpar
  · -- parity swap
    set Add := gadNums (tileOf (sv A)) (rough A) with hAdd
    set τ' := if Add.countP odd % 2 = 0 then tauB else tauA with hτ'
    have hτ : τ' = tauA ∨ τ' = tauB := by
      rw [hτ']; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨hkc, hk1, hfix, hgood, hDn, hDel'⟩ := swap_facts (r := r) hτ (A := A) (by omega)
    set k' := swapK τ' A
    have hodd : (Add.countP odd + (gadNums τ' k').countP odd) % 2 = 1 := by
      have hk2 := coprime_odd hkc
      rw [hτ']
      split_ifs with h
      · rw [odd_count_tauB hk2]; omega
      · rw [odd_count_tauA hk2]; omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      layout_gen n r A true (gadNums τ' k') Add [(τ', k')] (by omega) hA20 hAN (by omega)
        (fun _ => ⟨hA1, hAtop, hAcore⟩) hDn hDel' (by simp) rfl
        (by
          intro g hg
          rw [List.mem_singleton] at hg
          subst hg
          exact ⟨Or.inl hfix, hgood, by omega, hkc⟩) (by simp [hAdd])
    refine ⟨r, A, ((topList r A).filter (fun t => !true || t != A)).map gadOf ++ [(τ', k')],
      gadNums τ' k', Add, ?_⟩
    intro N cl cr E
    have hpi := parity_id A N (coreJ r) (gadNums τ' k') Add hDn
      (fun y hy => by obtain ⟨a, -, b, c, -⟩ := hDel' y hy; exact ⟨a, b, c⟩) (by omega) odd
    refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, hDel', ?_, g12, g13,
      by omega, hAN, hNA, hlinN, by omega⟩
    show (E.countP odd) % 2 = 0
    have h2 : E.countP odd + (gadNums τ' k').countP odd =
        E1.countP odd + E3.countP odd + Add.countP odd := hpi
    omega

end PowerProducts
