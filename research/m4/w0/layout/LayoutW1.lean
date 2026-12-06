import PowerProducts.M3Interfaces
import PowerProducts.LayoutM3

/-!
# W1 item I4: the layout (Lemma B) and the facts about `E` below n = 8462

Research file (branch `w0/layout`), not part of the Lake library. See `notes.md` next to it.

The library proves the M3 layout object only for `n ≥ 8462` (`layout_m3e`), because its proof
goes through the M3 room `RoomOK` and `16122 ≤ A`. The partition itself (`layout_gen`) only needs
`20 < A` and `A + 200 < 2n − j`; the latter is used **only** to place the cells of the swap
gadget `Del` (all `≤ A + 100`) below `hi = 2n − j`. Here:

* Part 1: `layout_gen_w` = `layout_gen` with `A + 200 < hi` weakened to `A < hi` plus
  "every cell of `Del` is `≤ hi`" (copies of `count_logic`, `layout_perm`, `parity_id`).
* Part 2: `expList_facts_w` = `expList_facts` with `500 ≤ A`, `A + 200 < N − j` weakened to
  `20 < A`, `A < N − j` (same conclusion).
* Part 3: grids (monotone, `decide +kernel`) for the size facts below 16122.
* Part 4: the object `layout_w1` for `n ≥ 1110`.
-/

namespace PowerProducts
set_option linter.unusedSimpArgs false

namespace W1L

/-! ## Part 1: the partition with the weak room `A < hi`, `Del ⊂ [1, hi]` -/

theorem count_logic_w (x cm A N j : ℕ) (c D sw : Prop) [Decidable c] [Decidable D] [Decidable sw]
    (h1 : 0 < x → x ≤ cm) (hc : c → 0 < x ∧ x ≤ 20 ∧ cm ≤ 20)
    (hD : D → 0 < x ∧ x ≤ N - j ∧ A < cm ∧ ¬ c) (hA : 20 < A) (hN : A < N - j)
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

/-- `layout_perm` with `A < N − j` and `Del ⊂ [1, N − j]`. -/
theorem layout_perm_w (r A N : ℕ) (sw : Bool) (Del Add : List ℕ) (extra : List (Tile × ℕ))
    (hA : 20 < A) (hN : A < N - coreJ r) (hj : coreJ r ≤ N)
    (hDel : Del.Nodup) (hDel' : ∀ y ∈ Del, 0 < y ∧ y ≤ N - coreJ r ∧ A < cellMax y ∧ ¬ coreCell r y)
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
  exact count_logic_w x (cellMax x) A N j (coreCell r x) (x ∈ Del) (sw = true) (le_cellMax)
    (fun h => coreCell_cellMax h) (fun h => by obtain ⟨a, b, c, d⟩ := hDel' x h; exact ⟨a, b, c, d⟩)
    hA hN hj

/-- `parity_id` with `Del ⊂ [1, N − j]`. -/
theorem parity_id_w (A N j : ℕ) (Del Add : List ℕ) (hDel : Del.Nodup)
    (hDel' : ∀ y ∈ Del, 0 < y ∧ y ≤ N - j ∧ A < cellMax y)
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
/-- `layout_gen` with `A < 2n − j` and `Del ⊂ [1, 2n − j]` instead of `A + 200 < 2n − j`. -/
theorem layout_gen_w (n r A : ℕ) (sw : Bool) (Del Add : List ℕ) (extra : List (Tile × ℕ))
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n)
    (hA20 : 20 < A) (hAN : A < 2 * n - coreJ r) (hj : coreJ r ≤ 2 * n)
    (hAtop : sw = true → 1 ≤ A ∧ topCell A ∧ ¬ coreCell r A)
    (hDel : Del.Nodup)
    (hDel' : ∀ y ∈ Del, 0 < y ∧ A < 10 * y ∧ y ≤ A + 100 ∧ A < cellMax y ∧ ¬ coreCell r y)
    (hDelN : ∀ y ∈ Del, y ≤ 2 * n - coreJ r)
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
    layout_perm_w r A N sw Del Add extra hA20 (by omega) (by omega) hDel
      (fun y hy => by
        obtain ⟨a, -, -, d, e⟩ := hDel' y hy
        exact ⟨a, hDelN y hy, d, e⟩) hextra hAddN hAddM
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

end W1L
end PowerProducts
