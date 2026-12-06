import PowerProducts.M3Interfaces
import PowerProducts.LayoutM3
import PowerProducts.WindowsTargets
import PowerProducts.Ladder
import PowerProducts.TwinGrid

/-!
# M3: the interface specs proved so far

The nodes L0+E, W, T, N, G-T and F-(T) of `research/m3_proof.md` §6.2, stated against the
definitions of `PowerProducts/M3Interfaces.lean` (namespace `PowerProducts.M3I`):
* `layoutM3eSpec : M3I.LayoutM3eSpec` — from `layout_m3e` (`PowerProducts/LayoutM3.lean`);
* `windowSpec : M3I.WindowSpec` — from `patch_lemma` (`PowerProducts/WindowsTargets.lean`);
* `targetSpec : M3I.TargetSpec` — from `target_bound_ty` and `tile_type_facts` (same file);
* `ladderSpec : M3I.LadderSpec` — from `ladderSpec_gt` (`PowerProducts/Ladder.lean`);
* `twinLowSpec : M3I.TwinLowSpec`, `twinHighSpec : M3I.TwinHighSpec`, `twinSpec : M3I.TwinSpec` —
  proved in `PowerProducts/TwinGrid.lean` (imported here, not restated).

With `M3I.m3_of_specs` the M3 theorem (`∀ n ≥ 8462, Nonempty (Solution n)`) reduces to
`M3I.XSpec` (which consumes `ladderSpec` and `windowSpec`) and `M3I.ZSpec`; see
`m3_of_xz` below.
-/

namespace PowerProducts

/-- **L0 + E: `M3I.LayoutM3eSpec` holds** (it is the statement of `layout_m3e`). -/
theorem layoutM3eSpec : M3I.LayoutM3eSpec := layout_m3e

/-- **Node W: `M3I.WindowSpec` holds** (from `patch_lemma`). -/
theorem windowSpec : M3I.WindowSpec := by
  intro LP P0 hnd hg hbig hodd hev
  have hg' : ∀ p ∈ LP, 0 < p.2 ∧ p.2 ≤ 20 := fun p hp => ⟨(hg p hp).1, (hg p hp).2.1⟩
  rw [← List.countP_eq_length_filter] at hbig hodd hev
  obtain ⟨pos, SQW, hcov, hpos, hsh⟩ := patch_lemma LP P0 hnd hg' hbig hodd hev
  set SQP := LP.map (fun p => ((p.1, p.1 + p.2, pos p.2, pos p.2 + p.2) : Quad)) with hSQP
  have hP : PATCH = 108 := rfl
  refine ⟨SQP ++ SQW, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append]; exact hcov
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      have := hg p hp; have := hpos p hp
      simp only [M3I.SqN, M3I.sqP, IsSq]; omega
    · obtain ⟨x, d, rfl, -, -, hd2, -⟩ := hsh q hq
      simp only [M3I.SqN, M3I.sqP, IsSq]; omega
  · rw [← List.countP_eq_length_filter, List.countP_append]
    have h0 : SQW.countP (fun q => 10 < M3I.sqP q) = 0 := List.countP_eq_zero.2 (fun q hq => by
      obtain ⟨x, d, rfl, -⟩ := hsh q hq; simp [M3I.sqP])
    have h1 : SQP.countP (fun q => 10 < M3I.sqP q) = LP.countP (fun p => 10 < p.2) := by
      rw [hSQP, List.countP_map]
      exact List.countP_congr (fun p _ => by simp [M3I.sqP])
    omega
  · set S : Finset (ℤ × ℤ) := (({3, 5, 7, 9} : Finset ℕ) ∪
      ((LP.map Prod.snd).filter (fun g => 10 < g)).toFinset).image (fun d : ℕ => ((1 : ℤ), (d : ℤ)))
    have hsub : ((SQP ++ SQW).filter M3I.nonBlk |>.map ish).toFinset ⊆ (SQP.map ish).toFinset ∪ S := by
      intro z hz
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_append] at hz
      obtain ⟨q, ⟨hq | hq, hnb⟩, rfl⟩ := hz
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hq))
      · refine Finset.mem_union_right _ ?_
        obtain ⟨x, d, rfl, -, -, hd2, hd⟩ := hsh q hq
        have hd3 : d ≠ 2 := by
          rintro rfl
          simp [M3I.nonBlk, IsBlk, IsSq] at hnb; omega
        have hish : ish (x, x + 1, x + d, x + d + 1) = ((1 : ℤ), (d : ℤ)) := by
          simp only [ish, Prod.mk.injEq]; push_cast; constructor <;> ring
        rw [hish]
        refine Finset.mem_image.2 ⟨d, ?_, rfl⟩
        rcases hd with hd | hd | ⟨hd1, hd2'⟩
        · exact absurd hd hd3
        · simp [hd]
        · rcases Nat.lt_or_ge 10 d with h10 | h10
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨hd2', by simpa using h10⟩))
          · refine Finset.mem_union_left _ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hS : S.card ≤ 5 := by
      refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
      have h4 : ({3, 5, 7, 9} : Finset ℕ).card = 4 := rfl
      have hf := List.toFinset_card_le ((LP.map Prod.snd).filter (fun g => 10 < g))
      rw [← List.countP_eq_length_filter, List.countP_map] at hf
      have : (LP.countP ((fun g => decide (10 < g)) ∘ Prod.snd)) = LP.countP (fun p => 10 < p.2) := rfl
      omega
    have hP' : (SQP.map ish).toFinset.card ≤ LP.length := by
      have := List.toFinset_card_le (SQP.map ish); simpa [hSQP] using this
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem defX_eq_sDef (T : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (sw : Bool) : M3I.defX T sw = sDef T sw := by
  cases sw <;> simp [M3I.defX, sDef]

/-- **Node T: `M3I.TargetSpec` holds** (from `target_bound_ty`, `tile_type_facts`). -/
theorem targetSpec : M3I.TargetSpec := by
  have hmem : ∀ T ∈ tyAll, T ≠ typAB1 → T ≠ typAB2 → T ≠ typAB3 → T ∈ nonABTypes := by
    intro T hT h1 h2 h3
    rcases Finset.mem_insert.1 hT with rfl | hT
    · exact absurd rfl h1
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hT)
      exact mem_nonABTypes (Or.inl hτ) (by simp [isAB, h1, h2, h3])
  refine ⟨?_, ?_⟩
  · calc (tyAll.filter (fun T => T ≠ typAB1 ∧ T ≠ typAB2 ∧ T ≠ typAB3)).card
        ≤ nonABTypes.toFinset.card := Finset.card_le_card (fun T hT => by
          obtain ⟨hT, h1, h2, h3⟩ := Finset.mem_filter.1 hT
          exact List.mem_toFinset.2 (hmem T hT h1 h2 h3))
      _ ≤ nonABTypes.length := List.toFinset_card_le _
      _ = 45 := tile_type_facts.2.2.2.2.2.1
  · intro Y s1 s2 hnd hY
    have e : (Y.map (fun y => M3I.defX y.1 y.2)).sum + M3I.defX typStar s1 + M3I.defX typStar s2 =
        (Y.map (fun y => sDef y.1 y.2)).sum + sDef typStar s1 + sDef typStar s2 := by
      simp only [defX_eq_sDef]
    have key := fun b => target_bound_ty Y s1 s2
      (fun y hy => hmem y.1 (hY y hy).1 (hY y hy).2.1 (hY y hy).2.2.1 (hY y hy).2.2.2) hnd b
    rw [e]
    exact ⟨key 0, key 1, key 2, key 3⟩

/-- **Node N: `M3I.LadderSpec` holds** (for `NEED > 12179`, as the spec states). -/
theorem ladderSpec : M3I.LadderSpec := ladderSpec_gt

/-- **M3 from the two remaining nodes X and Z.** -/
theorem m3_of_xz (hX : M3I.XSpec) (hZ : M3I.ZSpec) : ∀ n, 8462 ≤ n → Nonempty (Solution n) :=
  M3I.m3_of_specs layoutM3eSpec hX twinSpec hZ

#print axioms ladderSpec
#print axioms twinSpec
#print axioms layoutM3eSpec
#print axioms windowSpec
#print axioms targetSpec

end PowerProducts
