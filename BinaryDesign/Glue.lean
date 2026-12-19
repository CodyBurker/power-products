import BinaryDesign.RunCut

/-!
# Glue (LEAN): the three specs give `DesignLOpen n`, hence `BinaryTheorem`

`designL_open_of_specs n hn hC hI hR : DesignLOpen n` takes `CountSpec n` and `IntervalsSpec n`
as hypotheses (they are proven in `Count.lean` and `Intervals.lean`, not imported here), and
`RunCutSpec n` (proven in `RunCut.lean`). `binary_of_specs` then gives `BinaryTheorem`.

Cover goes through `Cover.cover_of_surj_partition`; column 1's length is counted directly from
`CountSpec` (`junk1_length`), not from `designL_len1` (which assumes cover).
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-! ## Column 1's length -/

theorem junk1_length (n : ℕ) :
    (junk1 n).length = (junkRaw n).length + 4 * ((allq n).length - qNeed n) := by
  unfold junk1
  rw [List.length_append, List.length_mergeSort, List.length_flatMap]
  have h : ∀ g ∈ (allq n).drop (qNeed n), (fun g : SignedGroup => (g.map Prod.fst).length) g =
      (fun _ => 4) g := by
    intro g hg
    simp only [List.length_map]
    exact allq_len4 n g (List.mem_of_mem_drop hg)
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, List.length_drop, smul_eq_mul]
  ring

/-! ## Membership bridges into `partExps` -/

theorem mem_partExps_of_groups {n x : ℕ} (h : x ∈ gExps (designL n).groups) :
    x ∈ partExps n (toPart (designL n)) := by
  rw [mem_gExps] at h
  obtain ⟨g, hg, hx⟩ := h
  simp only [partExps, toPart, List.mem_append]
  left; left
  rw [List.mem_map] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, List.mem_flatMap.2 ⟨g, hg, ht⟩, rfl⟩

theorem mem_partExps_of_junk1 {n x : ℕ} (h : x ∈ junk1 n) :
    x ∈ partExps n (toPart (designL n)) := by
  simp only [partExps, toPart, List.mem_append]
  left; right; exact h

theorem gExps_ctrs_sub (n x : ℕ) (h : x ∈ gExps (ctrs n)) : x ∈ gExps (ctrsSw n) := by
  rw [mem_gExps] at h ⊢
  obtain ⟨g, hg, hx⟩ := h
  simp only [ctrs, List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  refine ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, ?_⟩
  by_cases h0 : j = 0
  · simp only [h0, ↓reduceIte, ctrSw, ctr, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h <;> simp [h]
  · simp only [h0, ↓reduceIte]; exact hx

theorem gExps_atoms_sub (n x : ℕ) (sw : Bool) (h : x ∈ gExps (atoms n false)) :
    x ∈ gExps (atoms n sw) := by
  cases sw
  · exact h
  · simp only [atoms, gExps_append, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (gExps_ctrs_sub n x h))
    · exact Or.inr h

theorem mem_partExps_of_atoms {n x : ℕ} (h : x ∈ gExps (atoms n false)) :
    x ∈ partExps n (toPart (designL n)) := by
  apply mem_partExps_of_groups
  show x ∈ gExps (atoms n (needSw n) ++ (allq n).take (qNeed n))
  rw [gExps_append]
  exact List.mem_append_left _ (gExps_atoms_sub n x _ h)

theorem mem_partExps_of_allq {n x : ℕ} (h : x ∈ gExps (allq n)) :
    x ∈ partExps n (toPart (designL n)) := by
  rw [← List.take_append_drop (qNeed n) (allq n), gExps_append, List.mem_append] at h
  rcases h with h | h
  · apply mem_partExps_of_groups
    show x ∈ gExps (atoms n (needSw n) ++ (allq n).take (qNeed n))
    rw [gExps_append]
    exact List.mem_append_right _ h
  · apply mem_partExps_of_junk1
    unfold junk1
    exact List.mem_append_right _ h

theorem mem_partExps_of_junkRaw {n x : ℕ} (h : x ∈ junkRaw n) :
    x ∈ partExps n (toPart (designL n)) := by
  apply mem_partExps_of_junk1
  unfold junk1
  exact List.mem_append_left _ (List.mem_mergeSort.2 h)

theorem hole_mem_junkRaw (n : ℕ) : hole n ∈ junkRaw n := by
  unfold junkRaw; simp

theorem one_mem_junkRaw (n : ℕ) (h : n % 4 = 2) : 1 ∈ junkRaw n := by
  unfold junkRaw; simp [h]

/-! ## Surjectivity and `DesignLOpen` -/

theorem designL_surj (n : ℕ) (hI : IntervalsSpec n) (hR : RunCutSpec n) (x : ℕ)
    (hx : IsExp n x) : x ∈ partExps n (toPart (designL n)) := by
  have hAllq : ∀ gs : List SignedGroup, (∀ g ∈ gs, g ∈ allq n) → x ∈ gExps gs →
      x ∈ partExps n (toPart (designL n)) := by
    intro gs hsub h
    apply mem_partExps_of_allq
    rw [mem_gExps] at h ⊢
    obtain ⟨g, hg, hxg⟩ := h
    exact ⟨g, hsub g hg, hxg⟩
  rcases hI x hx with h | h | ⟨r, hr, hxr⟩ | h | ⟨h4, rfl⟩ | ⟨h4, h⟩
  · exact mem_partExps_of_atoms h
  · exact hAllq (coins n) (fun g hg => by unfold allq; simp [hg]) h
  · rcases hR r hr x hxr with h | h | h
    · exact hAllq (quads n) (fun g hg => by unfold allq; simp [hg]) h
    · exact hAllq (looses n) (fun g hg => by unfold allq; simp [hg]) h
    · exact mem_partExps_of_junkRaw h
  · subst h; exact mem_partExps_of_junkRaw (hole_mem_junkRaw n)
  · exact mem_partExps_of_junkRaw (one_mem_junkRaw n h4)
  · simp only [partExps, toPart, List.mem_append]
    right
    simp only [h4, ↓reduceIte]
    show x ∈ [eD n, 2 * eD n]
    rcases h with rfl | rfl <;> simp

/-- **Glue** (LEAN): Count, Intervals and RunCut give the open obligations of Design L. -/
theorem designL_open_of_specs (n : ℕ) (hn : 4096 ≤ n)
    (hC : CountSpec n) (hI : IntervalsSpec n) (hR : RunCutSpec n) : DesignLOpen n where
  quadSupply := hC.1
  slack := by have := hC.2; omega
  cover := by
    have hlen1 : start1 n + (designL n).junk.length = colLen n 1 := by
      have := hC.2
      show start1 n + (junk1 n).length = colLen n 1
      rw [junk1_length]; omega
    exact Cover.cover_of_surj_partition (P := toPart (designL n)) (by omega)
      ⟨fun k hk => by
        have := designL_len_cols n hn k hk
        convert this using 2 <;> rfl, hlen1⟩
      (designL_sizesMatch n hn hC.1)
      (fun _ => designL_ghost n hn)
      (fun x h1 h2 h3 h4 => designL_surj n hI hR x ⟨h1, h2, h3, h4⟩)

/-- **BinaryTheorem from Count and Intervals** (LEAN; RunCut is `designL_runCut`). -/
theorem binary_of_specs
    (hC : ∀ n, 4096 ≤ n → CountSpec n) (hI : ∀ n, 4096 ≤ n → IntervalsSpec n) :
    BinaryTheorem :=
  binary_of_designLOpen fun n hn =>
    designL_open_of_specs n hn (hC n hn) (hI n hn) (designL_runCut n hn)

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_open_of_specs
#print axioms PowerProducts.DesignL.binary_of_specs
