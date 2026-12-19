import PowerProducts.M4.Interfaces
import PowerProducts.TwinGrid

/-!
# M4 node Q: from the exported twin data to the quad twin count (`M4I.TwQSpec`)

The odd non-block shapes `K = oddNB Rest` split into the family shapes (`famB S`: `(g, q)`,
`g ∈ [1, 10]`, `q ∈ S g`) and at most `m` others. (a) The family part has at most
`Σ_g |S g|` elements (fibres over `g` embed into `S g`). (b) `quad_extract` on the family part
leaves a remainder without quads; its fibres `R g` are weak Sidon subsets of `S g`
(`noQuad_of_noQuadL`), and `quadRem K ≤ |remainder| + m`.
-/

namespace PowerProducts
namespace M4Z

open M3I M4I M4Q

theorem sum10_eq (k : ℕ → ℕ) : sum10 k = ∑ i ∈ Finset.range 10, k (i + 1) := by
  rw [sum10, sum_range'_ten]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem sum10_le {k k' : ℕ → ℕ} (h : ∀ g, k g ≤ k' g) : sum10 k ≤ sum10 k' := by
  rw [sum10_eq, sum10_eq]
  exact Finset.sum_le_sum (fun i _ => h (i + 1))

/-- A set of family shapes is counted by its fibres over the min side. -/
theorem fam_card (F : Finset (ℤ × ℤ)) (hF : ∀ z ∈ F, 1 ≤ z.1 ∧ z.1 ≤ 10 ∧ 0 ≤ z.2) :
    F.card = sum10 (fun g => ((F.filter (fun z => shP z = g)).image shQ).card) := by
  rw [sum10_eq, Finset.card_eq_sum_card_fiberwise (f := fun z => shP z - 1) (t := Finset.range 10)
    (fun z hz => by
      have := hF z hz
      have e := Int.toNat_of_nonneg (show 0 ≤ z.1 by omega)
      simp only [Finset.mem_coe, Finset.mem_range, Finset.coe_range, Set.mem_Iio, shP]
      omega)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have e : F.filter (fun z => shP z - 1 = i) = F.filter (fun z => shP z = i + 1) := by
    refine Finset.filter_congr (fun z hz => ?_)
    have := hF z hz
    have e := Int.toNat_of_nonneg (show 0 ≤ z.1 by omega)
    simp only [shP]
    omega
  rw [e, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
  have h1 := hF x hx.1
  have h2 := hF y hy.1
  have e1 := Int.toNat_of_nonneg (show 0 ≤ x.1 by omega)
  have e2 := Int.toNat_of_nonneg (show 0 ≤ x.2 by omega)
  have e3 := Int.toNat_of_nonneg (show 0 ≤ y.1 by omega)
  have e4 := Int.toNat_of_nonneg (show 0 ≤ y.2 by omega)
  simp only [shP, shQ] at hx hy hxy
  apply Prod.ext <;> omega

theorem famB_true {S : ℕ → Finset ℕ} {z : ℤ × ℤ} (h : famB S z = true) :
    1 ≤ z.1 ∧ z.1 ≤ 10 ∧ 0 ≤ z.2 ∧ shQ z ∈ S (shP z) := by
  simpa [famB, shP, shQ] using h

/-- The image of the `g`-fibre of the family shapes lies in `S g`. -/
theorem fibre_sub {S : ℕ → Finset ℕ} (F : Finset (ℤ × ℤ)) (hF : ∀ z ∈ F, famB S z = true)
    (g : ℕ) : (F.filter (fun z => shP z = g)).image shQ ⊆ S g := by
  intro q hq
  simp only [Finset.mem_image, Finset.mem_filter] at hq
  obtain ⟨z, ⟨hz, rfl⟩, rfl⟩ := hq
  exact (famB_true (hF z hz)).2.2.2

theorem toList_split (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → Bool) :
    K.toList.Perm ((K.filter (fun z => p z = true)).toList ++
      (K.filter (fun z => p z = false)).toList) := by
  rw [List.perm_ext_iff_of_nodup K.nodup_toList]
  · intro z
    simp only [Finset.mem_toList, List.mem_append, Finset.mem_filter]
    cases p z <;> simp
  · refine List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [Finset.mem_toList, Finset.mem_filter] at ha hb
    rw [ha.2] at hb
    exact Bool.noConfusion hb.2

/-- **Node Q of M4: `M4I.TwQSpec` holds.** -/
theorem twQSpec : TwQSpec := by
  intro Rest S m _ hoth
  set K := oddNB Rest with hK
  set Fam := K.filter (fun z => famB S z = true) with hFam
  set Oth := K.filter (fun z => famB S z = false) with hOth
  have hsplit : Fam.card + Oth.card = K.card := by
    have := Finset.card_filter_add_card_filter_not (s := K) (fun z => famB S z = true)
    simpa [hFam, hOth] using this
  have hO : Oth.card ≤ m := hoth
  have hFm : ∀ z ∈ Fam, famB S z = true := fun z hz => (Finset.mem_filter.1 hz).2
  have hFr : ∀ z ∈ Fam, 1 ≤ z.1 ∧ z.1 ≤ 10 ∧ 0 ≤ z.2 := fun z hz => by
    obtain ⟨a, b, c, -⟩ := famB_true (hFm z hz); exact ⟨a, b, c⟩
  have htw : twinlessNB Rest = K.card := rfl
  refine ⟨?_, fun hpairs => ?_⟩
  · -- (a)
    have hF := fam_card Fam hFr
    have hle := sum10_le (fun g => Finset.card_le_card (fibre_sub Fam hFm g))
    omega
  · -- (b): quads out of the family shapes
    obtain ⟨Qs, Rm, hperm, hq, hnq⟩ := quad_extract shP shQ Fam.toList
    have hRnd : Rm.Nodup := ((hperm.nodup_iff.1 (Finset.nodup_toList _)).sublist
      (List.sublist_append_right _ _))
    have hRsub : ∀ z ∈ Rm, z ∈ Fam := fun z hz =>
      Finset.mem_toList.1 (hperm.symm.subset (List.mem_append_right _ hz))
    set Rf := Rm.toFinset with hRf
    refine ⟨fun g => (Rf.filter (fun z => shP z = g)).image shQ, fun g => ?_, fun g => ?_, ?_⟩
    · exact fibre_sub Rf (fun z hz => hFm z (hRsub z (List.mem_toFinset.1 hz))) g
    · show NoQuad ((Rf.filter (fun z => shP z = g)).image shQ)
      have e : (Rf.filter (fun z => shP z = g)).image shQ =
          ((Rm.filter (fun z => shP z = g)).map shQ).toFinset := by
        ext q
        simp [hRf, List.mem_filter]
      rw [e]
      exact noQuad_of_noQuadL shP shQ Rm hnq g
    · show twQ Rest ≤ m + sum10 (fun g => ((Rf.filter (fun z => shP z = g)).image shQ).card)
      have hRc : Rf.card = Rm.length := List.toFinset_card_of_nodup hRnd
      have hRfam := fam_card Rf (fun z hz => hFr z (hRsub z (List.mem_toFinset.1 hz)))
      have hP : K.toList.Perm (flatQ Qs ++ (Rm ++ Oth.toList)) := by
        refine (toList_split K (famB S)).trans ?_
        rw [← List.append_assoc]
        exact hperm.append_right _
      have hle : quadRem K ≤ Rm.length + Oth.card := by
        refine Nat.sInf_le ⟨Qs, Rm ++ Oth.toList, hP, hq, ?_⟩
        rw [List.length_append, Finset.length_toList]
      have hq' : twQ Rest = quadRem K := by
        rw [twQ, if_pos hpairs]
      rw [hq']
      omega

/-- The least quad remainder is attained. -/
theorem quadRem_spec (K : Finset (ℤ × ℤ)) :
    ∃ (Qs : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))) (Rm : List (ℤ × ℤ)),
      K.toList.Perm (flatQ Qs ++ Rm) ∧ (∀ x ∈ Qs, IsQuad shP shQ x) ∧ Rm.length = quadRem K :=
  Nat.sInf_mem (s := {k | ∃ (Qs : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)))
    (Rm : List (ℤ × ℤ)), K.toList.Perm (flatQ Qs ++ Rm) ∧ (∀ x ∈ Qs, IsQuad shP shQ x) ∧
      Rm.length = k}) ⟨_, [], K.toList, by simp [flatQ], by simp, rfl⟩

end M4Z
end PowerProducts

#print axioms PowerProducts.M4Z.twQSpec
#print axioms PowerProducts.M4Z.quadRem_spec
