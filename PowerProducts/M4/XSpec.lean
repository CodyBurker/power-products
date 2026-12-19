import PowerProducts.M4.Interfaces
import PowerProducts.M4.Ladder
import PowerProducts.ExpPartitionM3

/-!
# M4 node X: `M4I.XSpec4` (exponent partition with the twin data for quads)

The proof of `xSpec_of` (`PowerProducts/ExpPartitionM3.lean`) with
* the M4 ladder (`LadderSpec4`: regime 0, `NEED ≥ 8058`);
* instead of the counts `k_g`, the q-sets `S g` of the regular gap-`g` squares (non-block, not
  irregular), deduplicated by `q` (`twin_bound4`): `HullFitS` as in M3's `GSet.twin_bound`;
* `otherNB S Rest ≤ 18`: an odd non-block shape outside the families is the shape of an
  irregular gap square (≤ 3, `GSet.irr_len`) or of a window square (≤ |LP| + 5 ≤ 15).
-/

namespace PowerProducts
namespace M4X

open M3I M4I XP

section
variable {E L : List ℕ} {A hi Atop kh B : ℕ} {SQ : List Quad} {LP : List (ℕ × ℕ)}

/-- **Twin data of the gap squares.** -/
theorem twin_bound4 (h : GSet E L A hi Atop kh B SQ LP) :
    ∃ S : ℕ → Finset ℕ, (∀ g, 1 ≤ g → g ≤ 10 → HullFitS g ((A + 5) / 6) Atop (S g)) ∧
      ∀ s ∈ SQ, nonBlk s = true → Irr Atop kh s = false → famB S (ish s) = true := by
  set SQnb := SQ.filter nonBlk with hSQnb
  set R := SQnb.filter (fun s => !Irr Atop kh s) with hRdef
  have hRsub : R.Sublist SQ := List.filter_sublist.trans List.filter_sublist
  have hRmem : ∀ s ∈ R, s ∈ SQ ∧ Irr Atop kh s = false := by
    intro s hs
    refine ⟨hRsub.subset hs, ?_⟩
    have := (List.mem_filter.1 hs).2
    simpa using this
  set f : Quad → ℕ := fun s => s.2.2.1 - s.1 with hf
  refine ⟨fun g => ((R.filter (fun x => qgap x = g)).map f).toFinset, ?_, ?_⟩
  · intro g hg1 hg10
    set Rg := R.filter (fun x => qgap x = g) with hRg
    obtain ⟨hsub, hpw, hlen⟩ := dedup_key f Rg
    set T0 := Rg.pwFilter (fun x y => f x ≠ f y) with hT0
    have hmem : ∀ s ∈ T0, s ∈ SQ ∧ Irr Atop kh s = false ∧ qgap s = g := by
      intro s hs
      have hs' := hsub.subset hs
      have := (List.mem_filter.1 hs').2
      exact ⟨(hRmem s (List.mem_filter.1 hs').1).1, (hRmem s (List.mem_filter.1 hs').1).2,
        by simpa using this⟩
    have hT0sub : T0.Sublist (SQ.filter (fun x => qgap x = g)) :=
      hsub.trans (hRsub.filter _)
    have hsnd : (T0.map (fun s => (s.1, s.2.2.1 - s.1))).map Prod.snd = T0.map f := by
      simp [List.map_map, Function.comp_def, hf]
    have hnd : (T0.map f).Nodup := List.pairwise_map.2 hpw
    refine ⟨T0.map (fun s => (s.1, s.2.2.1 - s.1)), by rw [hsnd]; exact hnd, ?_, ?_, ?_, ?_⟩
    · rw [hsnd]
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · rw [List.mem_toFinset] at hx ⊢
        exact (hsub.map f).subset hx
      · rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
    · rw [List.pairwise_map]
      refine ((h.hGP.2.2.2.2.1 g).sublist hT0sub).imp_of_mem ?_
      intro s t hs ht hst
      obtain ⟨hsSQ, -, hqs⟩ := hmem s hs
      obtain ⟨a, g', q, rfl, -, -, -, -, -⟩ := h.sq_info hsSQ
      simp only [qgap] at hqs hst ⊢
      omega
    · intro u hu
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
      obtain ⟨hsSQ, hirr, hqs⟩ := hmem s hs
      obtain ⟨a, g', q, rfl, -, -, hc1, -, -⟩ := h.sq_info hsSQ
      simp only [qgap, Irr, decide_eq_false_iff_not] at hqs hirr ⊢
      have := h.hlo a hc1.1
      omega
    · intro u hu
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
      obtain ⟨hsSQ, hirr, hqs⟩ := hmem s hs
      obtain ⟨a, g', q, rfl, -, hq, hc1, hc2, -⟩ := h.sq_info hsSQ
      simp only [qgap, Irr, decide_eq_false_iff_not] at hqs hirr ⊢
      rw [show a + g' - a = g' by omega] at hqs
      subst hqs
      rw [show a + q - a = q by omega]
      refine ⟨?_, by omega⟩
      have ra := h.inR_of_pair hc1 (by omega)
      have rb := h.inR_of_pair hc2 (by omega)
      unfold PD
      rw [inD_iff g' (q % 210) (Nat.mod_lt _ (by norm_num))]
      exact ⟨a % 210, (a + q) % 210, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
        ra, rb, by omega⟩
  · intro s hs hnb hirr
    have hsR : s ∈ R := List.mem_filter.2 ⟨List.mem_filter.2 ⟨hs, hnb⟩, by simp [hirr]⟩
    obtain ⟨hsq, hp1, hp10⟩ := h.sq_bounds hs
    obtain ⟨a, g', q, rfl, h0, hq, -, -, -⟩ := h.sq_info hs
    simp only [sqP] at hp1 hp10
    have hmemS : f (a, a + g', a + q, a + q + g') ∈
        ((R.filter (fun x => qgap x = g')).map f).toFinset := by
      rw [List.mem_toFinset]
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨hsR, by simp [qgap]⟩)
    simp only [hf] at hmemS
    rw [show a + q - a = q by omega] at hmemS
    simp only [famB, ish]
    apply decide_eq_true
    push_cast
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show ((a : ℤ) + q - a).toNat = q by omega, show ((a : ℤ) + g' - a).toNat = g' by omega]
    exact hmemS

end

/-- **Node X of M4** from the ladder and window specs. -/
theorem xSpec4_of (hL : LadderSpec4) (hW : WindowSpec) : XSpec4 := by
  intro A hi Atop kh Del E hA hhi hroom hEnd hE4 hEodd hEF
  obtain ⟨-, hAAt, hAt100, -, hEmem, hEtop, -, -, hEgap⟩ := hEF
  have hNEED : 8058 ≤ hi - (A + 5) / 6 := by omega
  obtain ⟨D, hD4, hDle, hLad⟩ := hL (hi - (A + 5) / 6) hNEED
  have hroom' := hroom
  unfold RoomOK at hroom'
  obtain ⟨blk0, Lad, Fill, P0, hLperm, hb0, hLadsq, hFill, hFl, hnsq, h33, hNEEDsum, hC⟩ :=
    hLad (hi - D)
  set B := hi - D with hBdef
  have hBA : A + 100 ≤ B := by omega
  have hDhi : D ≤ hi := by omega
  have hEtop' : ∀ x, Atop < x → x ≤ hi → x ∈ E := fun x h1 h2 => hEtop x (by omega) h2 (by omega)
  have hlo : ∀ x ∈ E, (A + 5) / 6 ≤ x := fun x hx => by have := hEmem x hx; omega
  set L := (List.range (B + 1)).filter (fun x => decide (x ∈ E)) with hLdef
  have hLmem : ∀ x, x ∈ L ↔ x ∈ E ∧ x ≤ B := by
    intro x
    rw [hLdef, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
  have hLsort : L.Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist
  have hLnd : L.Nodup := hLsort.imp (fun h => Nat.ne_of_lt h)
  have hnd2 : (L ++ List.range' (B + 1) D).Nodup := by
    refine List.nodup_append.2 ⟨hLnd, List.nodup_range', ?_⟩
    intro a ha b hb
    rw [hLmem] at ha
    rw [List.mem_range'_1] at hb
    omega
  have hEperm : E.Perm (L ++ List.range' (B + 1) D) := by
    rw [List.perm_ext_iff_of_nodup hEnd hnd2]
    intro x
    rw [List.mem_append, hLmem, List.mem_range'_1]
    constructor
    · intro hx
      have := hEmem x hx
      by_cases hxB : x ≤ B
      · exact Or.inl ⟨hx, hxB⟩
      · right; omega
    · rintro (h | h)
      · exact h.1
      · exact hEtop' x (by omega) (by omega)
  have hlen := hEperm.length_eq
  rw [List.length_append, List.length_range'] at hlen
  have hodd := hEperm.countP_eq (fun x => decide (x % 2 = 1))
  rw [List.countP_append] at hodd
  have hc := XP.countP_odd_range' (B + 1) (D / 2)
  rw [show 2 * (D / 2) = D by omega] at hc
  have hLodd : L.countP (fun x => decide (x % 2 = 1)) % 2 = 0 := by omega
  obtain ⟨SQ, LP, hGP⟩ := gp_aux L hLsort (by omega)
  have G : XP.GSet E L A hi Atop kh B SQ LP :=
    ⟨hLmem, hLsort, hEtop', by omega, by omega, hlo, hEgap, hGP⟩
  have hcnt := hGP.1.countP_eq (fun x => decide (x % 2 = 1))
  rw [List.countP_append] at hcnt
  have hsqodd := XP.countP_odd_flat_sq SQ (fun q hq => (G.sq_bounds hq).1.1)
  have hlpodd := XP.countP_odd_pcells LP
  have hLPodd : (LP.filter (fun p => p.2 % 2 = 1)).length % 2 = 0 := by omega
  have hlen2 := hGP.1.length_eq
  rw [List.length_append, length_flat_sq, XP.length_flat_pcells] at hlen2
  have hpar := XP.len_filter_parity LP
  have hLPev : (LP.filter (fun p => p.2 % 2 = 0)).length % 2 = 0 := by omega
  have hP0 : B + 1 ≤ P0 := by
    have : P0 ∈ List.range' (B + 1) D :=
      hLperm.subset (List.mem_append_right _ (by simp))
    rw [List.mem_range'_1] at this
    omega
  obtain ⟨hlpb, hbig⟩ := G.lp_bounds
  have hLPin : ∀ p ∈ LP, 1 ≤ p.2 ∧ p.2 ≤ 20 ∧ p.1 + p.2 < P0 := fun p hp =>
    ⟨(hlpb p hp).1, (hlpb p hp).2, by have := (G.lp_info hp).2.2; omega⟩
  obtain ⟨SQW, hWperm, hWsq, hWbig, hWcard⟩ := hW LP P0 hGP.2.2.2.1 hLPin hbig hLPodd hLPev
  have hLP10 := XP.LP_length_le LP hGP.2.2.2.1 hlpb hbig hLPodd hLPev
  obtain ⟨S, hS, hfam⟩ := twin_bound4 G
  have hperm : ((blk0 :: (Lad ++ Fill ++ (SQ ++ SQW))).flatMap sqList).Perm E := by
    refine List.Perm.trans ?_ hEperm.symm
    rw [List.perm_iff_count]
    intro z
    have c1 := List.perm_iff_count.1 hGP.1 z
    have c2 := List.perm_iff_count.1 hLperm z
    have c3 := List.perm_iff_count.1 hWperm z
    simp only [List.flatMap_cons, List.flatMap_append, List.count_append] at c1 c2 c3 ⊢
    omega
  have hcellE : ∀ q ∈ SQ ++ SQW, ∀ c ∈ sqList q, c ∈ E := by
    intro q hq c hc
    exact hperm.subset (List.mem_flatMap.2 ⟨q, by simp [hq], hc⟩)
  refine ⟨blk0, Lad, Fill, SQ ++ SQW, hperm, ?_, hb0, fun q hq => (hLadsq q hq).2, hFill, hFl,
    h33, hnsq, hNEEDsum, hC, ?_, ?_, S, hS, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | (hq | hq) | (hq | hq)
    · exact XP.blk_sqn hb0
    · exact (hLadsq q hq).1
    · exact XP.blk_sqn (hFill q hq)
    · exact (G.sq_bounds hq).1
    · exact (hWsq q hq).1
  · intro q hq
    have hsq : SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 := by
      rcases List.mem_append.1 hq with hq' | hq'
      · have := G.sq_bounds hq'; exact ⟨this.1, this.2.1, by omega⟩
      · exact hWsq q hq'
    have h1 := hlo _ (hcellE q hq q.1 (by simp [sqList]))
    have h2 := hEmem _ (hcellE q hq q.2.2.2 (by simp [sqList]))
    obtain ⟨⟨hsq1, hsq2, hsq3⟩, hp1, hp2⟩ := hsq
    simp only [IsSq] at hsq1
    simp only [sqQ]
    omega
  · rw [List.filter_append, List.length_append]
    have : SQ.filter (fun q => 10 < sqP q) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      have := (G.sq_bounds hq).2.2
      simp only [decide_eq_true_eq]; omega
    rw [this]
    simpa using hWbig
  · -- the odd shapes outside the families
    unfold otherNB oddNB
    set I := ((SQ.filter nonBlk).filter (Irr Atop kh)).map ish with hI
    set W := (SQW.filter nonBlk).map ish with hWd
    have hsub : ((oddKeys (((SQ ++ SQW).filter nonBlk).map ish)).filter
        (fun z => famB S z = false)) ⊆ I.toFinset ∪ W.toFinset := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hz, hzf⟩ := hz
      have hz' : z ∈ ((SQ ++ SQW).filter nonBlk).map ish := by
        rw [mem_oddKeys] at hz
        exact List.count_pos_iff.1 (by omega)
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz'
      rw [List.mem_filter, List.mem_append] at hs
      obtain ⟨hs | hs, hnb⟩ := hs
      · by_cases hirr : Irr Atop kh s = true
        · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem
            (List.mem_filter.2 ⟨List.mem_filter.2 ⟨hs, hnb⟩, hirr⟩)))
        · rw [hfam s hs hnb (by simpa using hirr)] at hzf
          exact absurd hzf (by simp)
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem
          (List.mem_filter.2 ⟨hs, hnb⟩)))
    have hIc : I.toFinset.card ≤ 3 := by
      have h1 := List.toFinset_card_le I
      have h3 : I.length ≤ 3 := by rw [hI, List.length_map]; exact G.irr_len
      omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Node X of M4 proven** (with `ladderSpec4` and M3's `windowSpec`). -/
theorem xSpec4 : XSpec4 := xSpec4_of M4L.ladderSpec4 windowSpec

end M4X
end PowerProducts

#print axioms PowerProducts.M4X.xSpec4
