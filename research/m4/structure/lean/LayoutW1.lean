-- Pinned copy of research/m4/w0/layout/LayoutW1.lean (branch w0/layout, commit f31bc5e), unmodified below.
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
  `400 ≤ A`, `A < N − j` (same conclusion).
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

/-! ## Part 2: node E with `20 < A`, `A < N − j` -/

/-- **Node E** (`expList_facts` of `LayoutM3.lean`, same conclusion) from `20 < A` and `A < N − j`
instead of `500 ≤ A` and `A + 200 < N − j` (`400 ≤ A` is needed for `8 k ≤ A` in a `τB` swap). -/
theorem expList_facts_w {A N j Atop : ℕ} {Del Add : List ℕ} (hA : 400 ≤ A) (hN : A < N - j)
    (hAdd : ∀ x ∈ Add, 0 < x ∧ A ≤ 6 * x ∧ x ≤ A)
    (hsw : (Del = [] ∧ Add = [] ∧ Atop = A) ∨
          ∃ τ', (τ' = tauA ∨ τ' = tauB) ∧ Del = gadNums τ' (swapK τ' A) ∧
            Add = gadNums (tileOf (sv A)) (rough A) ∧ A ∈ Add ∧
            Atop = V4.val τ'.t4 * swapK τ' A ∧ A < Atop ∧ Atop ≤ A + 100 ∧
            Nat.Coprime (swapK τ' A) 210 ∧
            A / V4.val τ'.t4 < swapK τ' A ∧ swapK τ' A ≤ A / V4.val τ'.t4 + 10 ∧
            (∀ y, A / V4.val τ'.t4 < y → y < swapK τ' A → ¬ Nat.Coprime y 210) ∧
            ((τ' = tauA ∧ Del = [swapK τ' A, 2 * swapK τ' A, 3 * swapK τ' A, 6 * swapK τ' A]) ∨
              (τ' = tauB ∧
                Del = [4 * swapK τ' A, 5 * swapK τ' A, 8 * swapK τ' A, 10 * swapK τ' A]))) :
    ∃ kh : ℕ,
      (kh = 0 ∨ (Nat.Coprime kh 210 ∧ A < 6 * kh ∧ kh ≤ A ∧ kh ∈ Del ∧ Atop = 6 * kh ∧
        Del = [kh, 2 * kh, 3 * kh, 6 * kh])) ∧
      A ≤ Atop ∧ Atop ≤ A + 100 ∧ (A < Atop → ¬ Nat.Coprime Atop 210) ∧
      (∀ x ∈ expList A N j Del Add, 0 < x ∧ A ≤ 6 * x ∧ x ≤ N - j) ∧
      (∀ x, A < x → x ≤ N - j → x ≠ Atop → x ∈ expList A N j Del Add) ∧
      (∀ x, Nat.Coprime x 210 → A < 6 * x → x ≤ A → x ≠ kh → x ∈ expList A N j Del Add) ∧
      (Del ≠ [] → A ∈ expList A N j Del Add) ∧
      (∀ a ∈ expList A N j Del Add, ∀ b ∈ expList A N j Del Add, a < b →
        (∀ y, a < y → y < b → y ∉ expList A N j Del Add) →
        (∀ y, a < y → y < b → Nat.Coprime y 210 → y = kh) ∧
        (b ≤ a + 10 ∨ (a < kh ∧ kh < b ∧ b ≤ a + 20))) := by
  -- the data of the swap
  obtain ⟨kh, hkh, hAtop1, hAtop2, hAtopR, hDelAbove, hDelRough, hAE⟩ :
      ∃ kh : ℕ,
        (kh = 0 ∨ (Nat.Coprime kh 210 ∧ A < 6 * kh ∧ kh ≤ A ∧ kh ∈ Del ∧ Atop = 6 * kh ∧
          Del = [kh, 2 * kh, 3 * kh, 6 * kh])) ∧
        A ≤ Atop ∧ Atop ≤ A + 100 ∧ (A < Atop → ¬ Nat.Coprime Atop 210) ∧
        (∀ x ∈ Del, A < x → x = Atop) ∧ (∀ x ∈ Del, Nat.Coprime x 210 → x = kh) ∧
        (Del ≠ [] → A ∈ Add) := by
    rcases hsw with ⟨h1, h2, h3⟩ | ⟨τ', -, -, -, hAA, h1, h2, h3, hkc, -, hk10, -, hc⟩
    · refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by simp [h1], by simp [h1],
        fun h => absurd h1 h⟩
    · set k := swapK τ' A
      have hk0 : 0 < k := coprime_pos hkc
      rcases hc with ⟨hτ, hD⟩ | ⟨hτ, hD⟩
      · have hm : Atop = 6 * k := by rw [h1, hτ, tauA_val]
        have hk6 : k ≤ A / 6 + 10 := by rw [hτ, tauA_val] at hk10; exact hk10
        have hA6 : A / 6 * 6 ≤ A := Nat.div_mul_le_self A 6
        refine ⟨k, Or.inr ⟨hkc, by omega, by omega, by rw [hD]; simp, hm, hD⟩, by omega, h3, ?_,
          ?_, ?_, fun _ => hAA⟩
        · intro _; rw [hm]; exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨3 * k, by ring⟩
        · intro x hx hxA
          rw [hD] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          omega
        · intro x hx hxc
          rw [hD] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hxc (not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨k, rfl⟩)
          · exact absurd hxc (not_coprime_of_dvd (p := 3) (by norm_num) (by norm_num) ⟨k, rfl⟩)
          · exact absurd hxc (not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨3 * k, by ring⟩)
      · have hm : Atop = 10 * k := by rw [h1, hτ, tauB_val]
        refine ⟨0, Or.inl rfl, by omega, h3, ?_, ?_, ?_, fun _ => hAA⟩
        · intro _; rw [hm]; exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨5 * k, by ring⟩
        · intro x hx hxA
          rw [hD] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          omega
        · intro x hx hxc
          rw [hD] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          exfalso
          rcases hx with rfl | rfl | rfl | rfl
          · exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨2 * k, by ring⟩ hxc
          · exact not_coprime_of_dvd (p := 5) (by norm_num) (by norm_num) ⟨k, rfl⟩ hxc
          · exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨4 * k, by ring⟩ hxc
          · exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨5 * k, by ring⟩ hxc
  -- Lemma 1
  have L1 : ∀ x ∈ expList A N j Del Add, 0 < x ∧ A ≤ 6 * x ∧ x ≤ N - j := by
    intro x hx
    rcases mem_expList.1 hx with ⟨⟨h1, h2, h3⟩, -⟩ | h | ⟨⟨h1, h2⟩, -⟩
    · exact ⟨h1, (nonbase_gt h1 h3).le, by omega⟩
    · obtain ⟨a, b, c⟩ := hAdd x h; exact ⟨a, b, by omega⟩
    · exact ⟨by omega, by omega, h2⟩
  -- Lemma 2 (a)
  have L2a : ∀ x, A < x → x ≤ N - j → x ≠ Atop → x ∈ expList A N j Del Add := by
    intro x h1 h2 h3
    exact mem_expList.2 (Or.inr (Or.inr ⟨⟨h1, h2⟩, fun hd => h3 (hDelAbove x hd h1)⟩))
  -- Lemma 2 (b)
  have L2b : ∀ x, Nat.Coprime x 210 → A < 6 * x → x ≤ A → x ≠ kh → x ∈ expList A N j Del Add := by
    intro x hc h1 h2 h3
    refine mem_expList.2 (Or.inl ⟨⟨coprime_pos hc, h2, by rw [cellMax_rough hc]; exact h1⟩, ?_⟩)
    exact fun hd => h3 (hDelRough x hd hc)
  have LA : Del ≠ [] → A ∈ expList A N j Del Add := fun h =>
    mem_expList.2 (Or.inr (Or.inl (hAE h)))
  refine ⟨kh, hkh, hAtop1, hAtop2, hAtopR, L1, L2a, L2b, LA, ?_⟩
  -- Lemmas 3, 3′
  intro a ha b hb hab hcons
  have G1 : ∀ y, a < y → y < b → Nat.Coprime y 210 → y = kh := by
    intro y h1 h2 hc
    by_contra hne
    have hy := hcons y h1 h2
    obtain ⟨-, ha6, -⟩ := L1 a ha
    obtain ⟨-, -, hbhi⟩ := L1 b hb
    by_cases hyA : y ≤ A
    · exact hy (L2b y hc (by omega) hyA hne)
    · by_cases hyt : y = Atop
      · exact hAtopR (by omega) (hyt ▸ hc)
      · exact hy (L2a y (by omega) (by omega) hyt)
  refine ⟨G1, ?_⟩
  have ha1 : 1 ≤ a := (L1 a ha).1
  obtain ⟨r1, r2⟩ := next_rough ha1
  set ρ1 := rho (roughCount a)
  by_cases hb1 : b ≤ ρ1
  · left; omega
  · have e1 := G1 ρ1 r1 (by omega) (rho_coprime _)
    obtain ⟨s1, s2⟩ := next_rough (show 1 ≤ ρ1 by omega)
    set ρ2 := rho (roughCount ρ1)
    by_cases hb2 : b ≤ ρ2
    · right; exact ⟨by omega, by omega, by omega⟩
    · have e2 := G1 ρ2 (by omega) (by omega) (rho_coprime _)
      omega

/-! ## Part 3: room grids below 16122 (top cells only) -/

/-- A top cell raises the gadget count by one. -/
theorem gadgetCount_top_step {B : ℕ} (ht : topCell (B + 1)) :
    gadgetCount B + 1 = gadgetCount (B + 1) := by
  classical
  unfold gadgetCount
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ B + 1), Finset.filter_insert,
    if_pos (show (tileOf (sv (B + 1))).t4 = sv (B + 1) from ht), Finset.card_insert_of_notMem]
  simp

/-- No top cell in `[a, b]` if the count does not move (exact counts, `b ≤ 40000`). -/
theorem no_top_of_gcF {a b A : ℕ} (hb : b ≤ 40000) (h : gcF b = gcF (a - 1)) (ha : 1 ≤ a)
    (haA : a ≤ A) (hAb : A ≤ b) : ¬ topCell A := by
  intro ht
  obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
  have e := gadgetCount_top_step ht
  have m1 := gadgetCount_mono (show a - 1 ≤ B by omega)
  have m2 := gadgetCount_mono hAb
  rw [gadgetCount_eq_gcF (by omega)] at m1
  rw [gadgetCount_eq_gcF hb] at m2
  omega

/-- One interval `[a, b]` of a room grid with margin `d`: no top cell in it, or
`b + d + 16 < 8 G(a)`. -/
def ivT (d a b : ℕ) : Bool :=
  decide (1 ≤ a) && decide (a ≤ b) && decide (b ≤ 40000) &&
    (decide (gcF b = gcF (a - 1)) || decide (b + d + 16 < 8 * gcF a))

def tChk (d top : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => ivT d a top
  | a :: b :: l => ivT d a (b - 1) && tChk d top (b :: l)

theorem ivT_sound {d a b A : ℕ} (hiv : ivT d a b = true) (ht : topCell A) (haA : a ≤ A)
    (hAb : A ≤ b) : A + d + 16 < 8 * gadgetCount A := by
  simp only [ivT, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hiv
  obtain ⟨⟨⟨h1, -⟩, hb⟩, h | h⟩ := hiv
  · exact absurd ht (no_top_of_gcF hb h h1 haA hAb)
  · have ga := gadgetCount_mono haA
    rw [gadgetCount_eq_gcF (by omega)] at ga
    omega

theorem tChk_sound {d top : ℕ} : ∀ (l : List ℕ) (a : ℕ), tChk d top (a :: l) = true →
    ∀ A, topCell A → a ≤ A → A ≤ top → A + d + 16 < 8 * gadgetCount A := by
  intro l
  induction l with
  | nil =>
    intro a hc A ht haA hA
    exact ivT_sound hc ht haA hA
  | cons b l ih =>
    intro a hc A ht haA hA
    simp only [tChk, Bool.and_eq_true] at hc
    by_cases hAb : A < b
    · exact ivT_sound hc.1 ht haA (by omega)
    · exact ih b hc.2 A ht (by omega) hA

/-- `hi = 2n − j = 8 gcount + 4 coreT` and `gcount + coreT = G(A)`: `hi + 16 ≥ 8 G(A)`. -/
theorem hi_ge_count {n r A : ℕ} (hr : r = n % 4) (hA : 20 ≤ A)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) :
    2 * n - coreJ r + 4 * coreT r = 8 * gadgetCount A ∧
      8 * gadgetCount A ≤ 2 * n - coreJ r + 16 := by
  have hh := hi_eq hr hc
  have e := gcount_add_coreT r A hA
  have ht := coreT_le r
  omega

/-- **A from n.** If `4 G(a) < n + 3` then `a < A`. -/
theorem A_gt_of_n {n r A a : ℕ} (hr : r = n % 4)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) (ha : 20 ≤ a)
    (ha' : a ≤ 40000) (hn : 4 * gcF a < n + 3) : a < A := by
  by_contra h
  have hm := gcount_mono r (show A ≤ a by omega)
  have e := gcount_add_coreT r a ha
  rw [gadgetCount_eq_gcF ha'] at e
  have hr4 : r < 4 := by omega
  obtain ⟨c0, c1, c2, c3⟩ := core_vals
  interval_cases r <;> omega

/-! ### Phase 1: `A + 210 ≤ hi` for `n ≥ 3198` -/

/-- Grid for margin 209 on `[6177, 16121]` (`grids.py 209 6177`, 83 intervals). -/
def pts209 : List ℕ := [6177, 6180, 6183, 6186, 6191, 6199, 6215, 6220, 6223, 6231, 6239, 6247,
  6263, 6279, 6287, 6295, 6311, 6335, 6336, 6343, 6359, 6367, 6375, 6391, 6407, 6415, 6439, 6471,
  6511, 6559, 6607, 6647, 6679, 6719, 6759, 6807, 6863, 6919, 6967, 6991, 7023, 7071, 7127, 7167,
  7207, 7247, 7287, 7343, 7423, 7503, 7583, 7671, 7783, 7903, 8031, 8175, 8327, 8495, 8631, 8783,
  8935, 9119, 9295, 9495, 9695, 9863, 10063, 10295, 10527, 10783, 11055, 11359, 11671, 12007,
  12375, 12719, 13095, 13503, 13943, 14415, 14895, 15407, 15935]

theorem pts209_ok : tChk 209 16121 pts209 = true := by decide +kernel

theorem gcF_6176 : gcF 6176 = 800 ∧ gcF 6179 = 800 := by decide +kernel

/-- Every `n ≥ 3198` with a top cell `A` of the right count: `6180 ≤ A`, `A + 210 ≤ hi`. -/
theorem room210 {n r A : ℕ} (hn : 3198 ≤ n) (hr : r = n % 4)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) (ht : topCell A) :
    6180 ≤ A ∧ A + 210 ≤ 2 * n - coreJ r := by
  obtain ⟨g1, g2⟩ := gcF_6176
  have h1 : 6176 < A := A_gt_of_n hr hc (by norm_num) (by norm_num) (by omega)
  have h2 : 6180 ≤ A := by
    by_contra h
    exact no_top_of_gcF (a := 6177) (b := 6179) (by norm_num) (by rw [g2]; exact g1.symm)
      (by norm_num) (by omega) (by omega) ht
  refine ⟨h2, ?_⟩
  obtain ⟨-, hge⟩ := hi_ge_count hr (by omega) hc
  rcases Nat.lt_or_ge A 16122 with h | h
  · have := tChk_sound _ _ pts209_ok A ht (by omega) (by omega)
    omega
  · have hh := hi_eq hr hc
    have hroom := room_all r A h
    unfold RoomOK Dbar at hroom
    omega

/-- Verbatim copy of `W1.LayoutW` (`research/m4/structure/lean/W1Interfaces.lean`, 3dc573f):
room `R` as a parameter (`R = 210` is the first version). -/
def LayoutW (n₁ A₀ R : ℕ) : Prop :=
  ∀ n, n₁ ≤ n → ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop kh : ℕ),
    A₀ ≤ A ∧ A + R ≤ 2 * n - coreJ r ∧ M3I.SWBlock r A Del Add Atop ∧
    M3I.EFacts A (2 * n - coreJ r) Del (expList A (2 * n) (coreJ r) Del Add) Atop kh ∧
    M3I.LayoutBody n r A gads Del Add

/-- `LayoutW n₁ A₀ R` from a room fact for top cells of the right count (`R ≥ 201`, `A₀ ≥ 500`). -/
theorem layoutW_of_room {n₁ A₀ R : ℕ} (hn₁ : 20 ≤ n₁) (hA₀ : 500 ≤ A₀) (hR : 201 ≤ R)
    (hroomA : ∀ n r A, n₁ ≤ n → r = n % 4 →
      (coreL r).length + (coreR r).length + 4 * gcount r A = n → topCell A →
      A₀ ≤ A ∧ A + R ≤ 2 * n - coreJ r) : LayoutW n₁ A₀ R := by
  intro n hn
  set r := n % 4 with hr
  set c := (coreL r).length + (coreR r).length with hcdef
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨-, -, hc13⟩ := core_length hr4
  have hcm := (core_length hr4).2.1
  set G := (n - c) / 4 with hG
  have hnG : c + 4 * G = n := by
    have : n % 4 = r := rfl
    omega
  have hgc : gcount r (selA r G) = G := gcount_selA r G
  have hG1 : 1 ≤ G := by omega
  obtain ⟨-, htop0, -⟩ := selA_top (r := r) hG1
  obtain ⟨hA0, hroom0⟩ := hroomA n r (selA r G) hn rfl (by rw [hgc]; exact hnG) htop0
  have e1 : selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4) =
      selA r G := rfl
  have e2 : coreJ (n % 4) = coreJ r := rfl
  obtain ⟨r', A, gads, Del, Add, Atop, hsw, h⟩ :=
    layout_m3s n (by rw [e1]; omega) (by rw [e1, e2]; omega)
  have h' := h
  dsimp only at h'
  obtain ⟨hr', -, -, -, hlen, -, -, -, -, -, hAddm, -, -, -, hg, -, -, hAN, -, -⟩ := h'
  obtain ⟨hA, hroom⟩ := hroomA n r' A hn hr' (by rw [← hg]; exact hlen) hsw.1.2.1
  obtain ⟨kh, hE⟩ := expList_facts (A := A) (N := 2 * n) (j := coreJ r') (Del := Del)
    (by omega) hAN
    (fun x hx => ⟨(hAddm x hx).1, (hAddm x hx).2.2.2.1, (hAddm x hx).2.2.2.2⟩) hsw.2
  exact ⟨r', A, gads, Del, Add, Atop, kh, hA, hroom, hsw, hE, h⟩

/-- **I4, phase 1.** `LayoutW 3198 6180 210` (sharp: `A + 210 ≤ hi` fails at n = 3197). -/
theorem layoutW_3198 : LayoutW 3198 6180 210 :=
  layoutW_of_room (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ hn hr hc ht => room210 hn hr hc ht)

/-- Generic room fact from a grid: for a top cell `A ≥ a` of the right count and a grid
`tChk d 16121 (a :: l)` (`grids.py d a`), `A + d < hi` (`d ≤ 559`; above 16121 from `room_all`). -/
theorem room_of_grid {n r A d a : ℕ} {l : List ℕ} (hchk : tChk d 16121 (a :: l) = true)
    (hd : d ≤ 559) (ha : 20 ≤ a) (hr : r = n % 4)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) (ht : topCell A)
    (haA : a ≤ A) : A + d < 2 * n - coreJ r := by
  obtain ⟨-, hge⟩ := hi_ge_count hr (by omega) hc
  rcases Nat.lt_or_ge A 16122 with h | h
  · have := tChk_sound _ _ hchk A ht haA (by omega)
    omega
  · have hh := hi_eq hr hc
    have hroom := room_all r A h
    unfold RoomOK Dbar at hroom
    omega


/-! ### Room 412: `A + 412 ≤ hi` for `n ≥ 5214` -/

/-- Grid for margin 411 on `[10009, 16121]` (`grids.py 411 10009`, 55 intervals). -/
def pts411 : List ℕ := [10009, 10010, 10013, 10014, 10021, 10045, 10069, 10093, 10125, 10133,
  10141, 10157, 10189, 10213, 10245, 10269, 10293, 10325, 10357, 10405, 10461, 10509, 10557,
  10613, 10677, 10757, 10837, 10917, 11013, 11109, 11205, 11333, 11445, 11557, 11685, 11813,
  11957, 12117, 12261, 12437, 12605, 12773, 12941, 13133, 13317, 13517, 13757, 13997, 14269,
  14509, 14781, 15061, 15373, 15693, 16045]

theorem pts411_ok : tChk 411 16121 pts411 = true := by decide +kernel

theorem gcF_10008 : gcF 10008 = 1304 ∧ gcF 10009 = 1304 := by decide +kernel

/-- Every `n ≥ 5214` with a top cell `A` of the right count: `10010 ≤ A`, `A + 412 ≤ hi`. -/
theorem room412 {n r A : ℕ} (hn : 5214 ≤ n) (hr : r = n % 4)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) (ht : topCell A) :
    10010 ≤ A ∧ A + 412 ≤ 2 * n - coreJ r := by
  obtain ⟨g1, g2⟩ := gcF_10008
  have h1 : 10008 < A := A_gt_of_n hr hc (by norm_num) (by norm_num) (by omega)
  have h2 : 10010 ≤ A := by
    by_contra h
    exact no_top_of_gcF (a := 10009) (b := 10009) (by norm_num) (by rw [g2]; exact g1.symm)
      (by norm_num) (by omega) (by omega) ht
  have := room_of_grid pts411_ok (by norm_num) (by norm_num) hr hc ht (by omega)
  exact ⟨h2, by omega⟩

/-- **I4, room 412.** `LayoutW 5214 10010 412` (sharp: `A + 412 ≤ hi` fails at n = 5213). -/
theorem layoutW_5214 : LayoutW 5214 10010 412 :=
  layoutW_of_room (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ hn hr hc ht => room412 hn hr hc ht)

/-! ### Room 457: `A + 457 ≤ hi` for `n ≥ 5398` -/

/-- Grid for margin 456 on `[10331, 16121]` (`grids.py 456 10331`, 88 intervals). -/
def pts456 : List ℕ := [10331, 10332, 10336, 10344, 10360, 10362, 10368, 10370, 10376, 10384, 10392, 10408, 10416,
  10420, 10424, 10430, 10432, 10434, 10440, 10448, 10456, 10460, 10464, 10472, 10476, 10480,
  10482, 10488, 10490, 10496, 10504, 10506, 10512, 10528, 10536, 10544, 10560, 10568, 10576,
  10584, 10608, 10624, 10640, 10656, 10672, 10696, 10736, 10776, 10800, 10832, 10864, 10904,
  10936, 10992, 11056, 11112, 11168, 11256, 11328, 11392, 11464, 11536, 11600, 11696, 11784,
  11888, 12000, 12120, 12216, 12344, 12456, 12592, 12720, 12848, 12992, 13136, 13280, 13448,
  13648, 13840, 14056, 14280, 14488, 14712, 14944, 15216, 15472, 15792]

theorem pts456_ok : tChk 456 16121 pts456 = true := by decide +kernel

theorem gcF_10330 : gcF 10330 = 1350 ∧ gcF 10331 = 1350 := by decide +kernel

/-- Every `n ≥ 5398` with a top cell `A` of the right count: `10332 ≤ A`, `A + 457 ≤ hi`. -/
theorem room457 {n r A : ℕ} (hn : 5398 ≤ n) (hr : r = n % 4)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) (ht : topCell A) :
    10332 ≤ A ∧ A + 457 ≤ 2 * n - coreJ r := by
  obtain ⟨g1, g2⟩ := gcF_10330
  have h1 : 10330 < A := A_gt_of_n hr hc (by norm_num) (by norm_num) (by omega)
  have h2 : 10332 ≤ A := by
    by_contra h
    exact no_top_of_gcF (a := 10331) (b := 10331) (by norm_num) (by rw [g2]; exact g1.symm)
      (by norm_num) (by omega) (by omega) ht
  have := room_of_grid pts456_ok (by norm_num) (by norm_num) hr hc ht (by omega)
  exact ⟨h2, by omega⟩

/-- **I4, room 457.** `LayoutW 5398 10332 457` (sharp: `A + 457 ≤ hi` fails at n = 5397). -/
theorem layoutW_5398 : LayoutW 5398 10332 457 :=
  layoutW_of_room (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ hn hr hc ht => room457 hn hr hc ht)
/-! ## Part 4: phase 2 — the object without the room condition, `n ≥ 1110` -/

open Classical in
/-- `M3I.LayoutBody` with `A + 200 < N − coreJ r` weakened to `A < N − coreJ r`. -/
def LayoutBodyW (n r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) : Prop :=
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
  4 * gads.length ≤ A ∧ A < N - coreJ r ∧ N ≤ 2 * A + 26 ∧ n ≤ A + 16

/-- With the room back, `LayoutBodyW` is M3's `LayoutBody`. -/
theorem layoutBody_of_W {n r A : ℕ} {gads : List (Tile × ℕ)} {Del Add : List ℕ}
    (h : LayoutBodyW n r A gads Del Add) (h2 : A + 200 < 2 * n - coreJ r) :
    M3I.LayoutBody n r A gads Del Add := by
  unfold LayoutBodyW at h
  unfold M3I.LayoutBody
  dsimp only at h ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -, a19,
    a20⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, h2, a19, a20⟩

/-- The swap multiplier is at most any rough `z > A / m`. -/
theorem swapK_le {τ : Tile} {A z : ℕ} (hz : Nat.Coprime z 210) (h : A / V4.val τ.t4 < z) :
    swapK τ A ≤ z := by
  unfold swapK
  rw [rough_le_iff (rho_coprime _), roughCount_rho]
  have hz0 : 0 < z := lt_of_le_of_lt (Nat.zero_le _) h
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have := roughCount_mono (show A / V4.val τ.t4 ≤ w by omega)
  rw [roughCount.eq_2, if_pos hz]
  omega

open Classical in
/-- `layout_m3s` with the weak room: `20 < A`, `A < hi`, and both swap gadgets `≤ hi`. -/
theorem layout_w_s (n : ℕ)
    (h20 : 20 < selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4))
    (hroom : selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4) <
      2 * n - coreJ (n % 4))
    (hfit : ∀ τ, (τ = tauA ∨ τ = tauB) → V4.val τ.t4 * swapK τ
      (selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4)) ≤
        2 * n - coreJ (n % 4)) :
    ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop : ℕ),
      M3I.SWBlock r A Del Add Atop ∧ Atop ≤ 2 * n - coreJ r ∧ LayoutBodyW n r A gads Del Add := by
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
  have hG1 : 1 ≤ G := by
    by_contra h0
    have hG0 : G = 0 := by omega
    have : selA r 0 = 0 := (Nat.find_eq_zero (gcount_unbounded r 0)).2 (Nat.zero_le _)
    rw [← hG0] at this
    omega
  obtain ⟨hA1, hAtop, hAcore⟩ := selA_top (r := r) hG1
  have hj := coreJ_le r
  have hAN : A < 2 * n - coreJ r := hroom
  have hNA : 2 * n ≤ 2 * A + 26 := by omega
  have hA20 : 20 < A := h20
  -- parity of the unswapped exponent set
  let E1 := (smoothList A).flatMap (classRun A)
  let E3 := List.range' (A + 1) (2 * n - coreJ r - A)
  let odd : ℕ → Bool := fun x => decide (x % 2 = 1)
  by_cases hpar : (E1.countP odd + E3.countP odd) % 2 = 0
  · -- no swap
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      layout_gen_w n r A false [] [] [] (by omega) hA20 hAN (by omega) (by simp)
        List.nodup_nil (by simp) (by simp) rfl rfl (by simp) rfl
    refine ⟨r, A, ((topList r A).filter (fun t => !false || t != A)).map gadOf ++ [], [], [], A,
      ⟨⟨hA1, hAtop, hAcore⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩, hAN.le, ?_⟩
    unfold LayoutBodyW
    intro N cl cr E
    have hpi := parity_id_w A N (coreJ r) [] [] List.nodup_nil (by simp) odd
    simp only [List.countP_nil, add_zero] at hpi
    refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, by simp, ?_, g12, g13,
      by omega, hAN, hNA, by omega⟩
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
    have hfit' : V4.val τ'.t4 * k' ≤ 2 * n - coreJ r := hfit τ' hτ
    have hDelN : ∀ y ∈ gadNums τ' k', y ≤ 2 * n - coreJ r := by
      intro y hy
      rcases hτ with h | h
      · rw [h, tauA_val] at hfit'
        rw [h, gadNums_tauA] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> omega
      · rw [h, tauB_val] at hfit'
        rw [h, gadNums_tauB] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> omega
    have hodd : (Add.countP odd + (gadNums τ' k').countP odd) % 2 = 1 := by
      have hk2 := coprime_odd hkc
      rw [hτ']
      split_ifs with h
      · rw [odd_count_tauB hk2]; omega
      · rw [odd_count_tauA hk2]; omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      layout_gen_w n r A true (gadNums τ' k') Add [(τ', k')] (by omega) hA20 hAN (by omega)
        (fun _ => ⟨hA1, hAtop, hAcore⟩) hDn hDel' hDelN (by simp) rfl
        (by
          intro g hg
          rw [List.mem_singleton] at hg
          subst hg
          exact ⟨Or.inl hfix, hgood, by omega, hkc⟩) (by simp [hAdd])
    refine ⟨r, A, ((topList r A).filter (fun t => !true || t != A)).map gadOf ++ [(τ', k')],
      gadNums τ' k', Add, V4.val τ'.t4 * k', ⟨⟨hA1, hAtop, hAcore⟩, Or.inr ?_⟩, hfit', ?_⟩
    · obtain ⟨b1, b2, b3, b4, b5⟩ := swapK_bounds hτ (A := A) (by omega)
      refine ⟨τ', hτ, rfl, rfl, (mem_gadget_top (by omega) hAtop).2
        ⟨by omega, (topCell_iff (by omega)).1 hAtop⟩, rfl, b3, b4, hkc, b1, b2, b5, ?_⟩
      rcases hτ with h | h
      · refine Or.inl ⟨h, ?_⟩
        show gadNums τ' (swapK τ' A) = _
        rw [h]; exact gadNums_tauA _
      · refine Or.inr ⟨h, ?_⟩
        show gadNums τ' (swapK τ' A) = _
        rw [h]; exact gadNums_tauB _
    unfold LayoutBodyW
    intro N cl cr E
    have hpi := parity_id_w A N (coreJ r) (gadNums τ' k') Add hDn
      (fun y hy => by
        obtain ⟨a, -, -, c, -⟩ := hDel' y hy
        exact ⟨a, hDelN y hy, c⟩) odd
    refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, hDel', ?_, g12, g13,
      by omega, hAN, hNA, by omega⟩
    show (E.countP odd) % 2 = 0
    have h2 : E.countP odd + (gadNums τ' k').countP odd =
        E1.countP odd + E3.countP odd + Add.countP odd := hpi
    omega

/-- One interval of the swap-fit grid: no top cell, or rough witnesses `z6 > b/6`, `z10 > b/10`
with `6 z6 + 16 ≤ 8 G(a)` and `10 z10 + 16 ≤ 8 G(a)`. -/
def ivS (a b z6 z10 : ℕ) : Bool :=
  decide (1 ≤ a) && decide (a ≤ b) && decide (b ≤ 40000) &&
    (decide (gcF b = gcF (a - 1)) ||
      (decide (b / 6 < z6) && decide (Nat.Coprime z6 210) && decide (b / 10 < z10) &&
        decide (Nat.Coprime z10 210) && decide (6 * z6 + 16 ≤ 8 * gcF a) &&
        decide (10 * z10 + 16 ≤ 8 * gcF a)))

def sChk (top : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [p] => ivS p.1 top p.2.1 p.2.2
  | p :: q :: l => ivS p.1 (q.1 - 1) p.2.1 p.2.2 && sChk top (q :: l)

theorem ivS_sound {a b z6 z10 A : ℕ} (hiv : ivS a b z6 z10 = true) (ht : topCell A)
    (haA : a ≤ A) (hAb : A ≤ b) :
    ∀ τ, (τ = tauA ∨ τ = tauB) → V4.val τ.t4 * swapK τ A + 16 ≤ 8 * gadgetCount A := by
  simp only [ivS, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hiv
  obtain ⟨⟨⟨h1, -⟩, hb⟩, h | ⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩⟩ := hiv
  · exact absurd ht (no_top_of_gcF hb h h1 haA hAb)
  · intro τ hτ
    have ga := gadgetCount_mono haA
    rw [gadgetCount_eq_gcF (by omega)] at ga
    rcases hτ with rfl | rfl
    · have hk := swapK_le (τ := tauA) (A := A) w2 (by
        rw [tauA_val]; exact lt_of_le_of_lt (Nat.div_le_div_right hAb) w1)
      rw [tauA_val]
      omega
    · have hk := swapK_le (τ := tauB) (A := A) w4 (by
        rw [tauB_val]; exact lt_of_le_of_lt (Nat.div_le_div_right hAb) w3)
      rw [tauB_val]
      omega

theorem sChk_sound {top : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ),
    sChk top (p :: l) = true → ∀ A, topCell A → p.1 ≤ A → A ≤ top →
      ∀ τ, (τ = tauA ∨ τ = tauB) → V4.val τ.t4 * swapK τ A + 16 ≤ 8 * gadgetCount A := by
  intro l
  induction l with
  | nil =>
    intro p hc A ht haA hA
    exact ivS_sound hc ht haA hA
  | cons q l ih =>
    intro p hc A ht haA hA
    simp only [sChk, Bool.and_eq_true] at hc
    by_cases hAb : A < q.1
    · exact ivS_sound hc.1 ht haA (by omega)
    · exact ih q hc.2 A ht (by omega) hA

/-- Swap-fit grid on `[2140, 16121]` (`grids.swap_grid(2140)`, 67 intervals, no skips). -/
def swPts : List (ℕ × ℕ × ℕ) := [(2140, 367, 221), (2202, 379, 227), (2270, 389, 233),
  (2330, 403, 241), (2410, 409, 247), (2454, 421, 253), (2526, 431, 257), (2570, 439, 263),
  (2630, 451, 271), (2706, 463, 277), (2770, 473, 283), (2830, 487, 293), (2922, 499, 299),
  (2990, 517, 307), (3070, 529, 317), (3170, 541, 323), (3230, 557, 331), (3310, 569, 341),
  (3410, 583, 349), (3490, 601, 361), (3606, 619, 373), (3714, 631, 379), (3786, 649, 389),
  (3890, 661, 397), (3966, 673, 403), (4030, 683, 409), (4090, 701, 421), (4206, 719, 431),
  (4310, 737, 443), (4422, 761, 457), (4566, 779, 467), (4670, 803, 481), (4810, 823, 493),
  (4930, 841, 509), (5046, 869, 521), (5210, 893, 533), (5330, 913, 551), (5478, 941, 563),
  (5630, 961, 577), (5766, 989, 593), (5930, 1013, 611), (6078, 1033, 619), (6190, 1061, 631),
  (6310, 1087, 653), (6522, 1129, 677), (6770, 1171, 703), (7026, 1213, 727), (7270, 1249, 751),
  (7494, 1297, 779), (7782, 1349, 811), (8094, 1403, 841), (8410, 1459, 877), (8754, 1517, 911),
  (9102, 1579, 949), (9474, 1639, 983), (9830, 1703, 1021), (10210, 1769, 1063),
  (10614, 1849, 1109), (11090, 1931, 1159), (11586, 2021, 1213), (12126, 2111, 1261),
  (12610, 2197, 1319), (13182, 2291, 1373), (13730, 2389, 1433), (14330, 2497, 1499),
  (14982, 2609, 1567), (15654, 2687, 1613)]

theorem swPts_ok : sChk 16121 swPts = true := by decide +kernel

theorem gcF_2139 : gcF 2139 = 278 := by decide +kernel

/-- For `n ≥ 1110` and a top cell `A` of the right count: `2140 ≤ A`, `A < hi`, and both
swap gadgets (`τA`, `τB`) end at most at `hi`. -/
theorem fit1110 {n r A : ℕ} (hn : 1110 ≤ n) (hr : r = n % 4)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) (ht : topCell A) :
    2140 ≤ A ∧ A < 2 * n - coreJ r ∧
      ∀ τ, (τ = tauA ∨ τ = tauB) → V4.val τ.t4 * swapK τ A ≤ 2 * n - coreJ r := by
  have h1 : 2139 < A := A_gt_of_n hr hc (by norm_num) (by norm_num) (by rw [gcF_2139]; omega)
  obtain ⟨-, hge⟩ := hi_ge_count hr (by omega) hc
  have hfit : ∀ τ, (τ = tauA ∨ τ = tauB) → V4.val τ.t4 * swapK τ A ≤ 2 * n - coreJ r := by
    intro τ hτ
    rcases Nat.lt_or_ge A 16122 with h | h
    · have := sChk_sound _ _ swPts_ok A ht (by simp [swPts]; omega) (by omega) τ hτ
      omega
    · have hh := hi_eq hr hc
      have hroom := room_all r A h
      unfold RoomOK Dbar at hroom
      have := (swapK_bounds hτ (A := A) (by omega)).2.2.2.1
      omega
  refine ⟨by omega, ?_, hfit⟩
  have h6 := hfit tauA (Or.inl rfl)
  have := (swapK_bounds (τ := tauA) (Or.inl rfl) (A := A) (by omega)).2.2.1
  omega

/-- The object W1 needs, without any room condition beyond `Atop ≤ hi`. -/
def LayoutW0 (n₁ A₀ : ℕ) : Prop :=
  ∀ n, n₁ ≤ n → ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop kh : ℕ),
    A₀ ≤ A ∧ Atop ≤ 2 * n - coreJ r ∧ M3I.SWBlock r A Del Add Atop ∧
    M3I.EFacts A (2 * n - coreJ r) Del (expList A (2 * n) (coreJ r) Del Add) Atop kh ∧
    LayoutBodyW n r A gads Del Add

/-- **I4, phase 2 layout.** `LayoutW0 1110 2140`. -/
theorem layoutW0_1110 : LayoutW0 1110 2140 := by
  intro n hn
  set r := n % 4 with hr
  set c := (coreL r).length + (coreR r).length with hcdef
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨-, -, hc13⟩ := core_length hr4
  have hcm := (core_length hr4).2.1
  set G := (n - c) / 4 with hG
  have hnG : c + 4 * G = n := by
    have : n % 4 = r := rfl
    omega
  have hgc : gcount r (selA r G) = G := gcount_selA r G
  have hG1 : 1 ≤ G := by omega
  obtain ⟨-, htop0, -⟩ := selA_top (r := r) hG1
  obtain ⟨hA0, hroom0, hfit0⟩ := fit1110 hn rfl (by rw [hgc]; exact hnG) htop0
  have e1 : selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4) =
      selA r G := rfl
  have e2 : coreJ (n % 4) = coreJ r := rfl
  obtain ⟨r', A, gads, Del, Add, Atop, hsw, hAt, h⟩ :=
    layout_w_s n (by rw [e1]; omega) (by rw [e1, e2]; omega) (by rw [e1, e2]; exact hfit0)
  have h' := h
  unfold LayoutBodyW at h'
  dsimp only at h'
  obtain ⟨hr', -, -, -, hlen, -, -, -, -, -, hAddm, -, -, -, hg, -, -, hAN, -, -⟩ := h'
  obtain ⟨hA, -, -⟩ := fit1110 hn hr' (by rw [← hg]; exact hlen) hsw.1.2.1
  obtain ⟨kh, hE⟩ := expList_facts_w (A := A) (N := 2 * n) (j := coreJ r') (Del := Del)
    (by omega) hAN
    (fun x hx => ⟨(hAddm x hx).1, (hAddm x hx).2.2.2.1, (hAddm x hx).2.2.2.2⟩) hsw.2
  exact ⟨r', A, gads, Del, Add, Atop, kh, hA, hAt, hsw, hE, h⟩

end W1L
end PowerProducts

#print axioms PowerProducts.W1L.layoutW_3198
#print axioms PowerProducts.W1L.layoutW0_1110
#print axioms PowerProducts.W1L.layoutBody_of_W
#print axioms PowerProducts.W1L.layoutW_5214
#print axioms PowerProducts.W1L.layoutW_5398
