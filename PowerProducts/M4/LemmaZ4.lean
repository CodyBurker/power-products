import PowerProducts.M4.Interfaces
import PowerProducts.M4.TwQ
import PowerProducts.LemmaZM3

/-!
# M4 node Z with quads: `lemmaZ_q : ZSpecW twQ c₁ c₂ c₃`

`lemmaZ_m3` (`PowerProducts/LemmaZM3.lean`) with zero-sum quads. The odd non-block shapes
`K = oddNB Rest` split as `flatQ Qz ++ Rmz` with `|Rmz| = twQ Rest` (`shape_extract`: the least
quad remainder if `Rest` has at least 45 twin pairs, otherwise no quads). The quads are lifted to
the leftovers `QL` of the shape pairing (`lift_shapes`). The non-AB key pairs `GP1` are paired by
type (`PP`, at most 45 unpaired `PL`); `u = min(|Qz|, |PP|)` quads are cancelled with `u`
pair-pairs (`cancel_quads`), the remaining key pairs `flatP PPr ++ PL` with twin pairs
(`cancel_pairs`): either `u = |Qz|` and the counting of M3 goes through with `twQ`, or
`u = |PP| < |Qz|`, then `Qz ≠ []`, `Rest` has `≥ 45` twin pairs and `|PL| ≤ 45`. The rest is
M3's absorber with the target table `(310, c₁, c₂, c₃)` (`TargetSpecT`), `22 ≤ c₁`, `21 ≤ c₂, c₃`.

`gad_split4` is `M3I.gad_split` (verbatim) with one more conclusion (the key pairs are non-AB).
-/

namespace PowerProducts
namespace M4ZQ

open M3I M4I M4Q

/-- The shape split: quads and the remainder, `|Rmz| = twQ Rest`; quads only if `Rest` has at
least 45 twin pairs. -/
theorem shape_extract (Rest : List Quad) :
    ∃ (Qz : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))) (Rmz : List (ℤ × ℤ)),
      (oddNB Rest).toList.Perm (flatQ Qz ++ Rmz) ∧ (∀ x ∈ Qz, IsQuad shP shQ x) ∧
      Rmz.length = twQ Rest ∧ (Qz ≠ [] → twinlessNB Rest + 91 ≤ Rest.length) := by
  by_cases hc : twinlessNB Rest + 91 ≤ Rest.length
  · obtain ⟨Qz, Rmz, h1, h2, h3⟩ := M4Z.quadRem_spec (oddNB Rest)
    exact ⟨Qz, Rmz, h1, h2, by rw [h3, twQ, if_pos hc], fun _ => hc⟩
  · refine ⟨[], (oddNB Rest).toList, by simp [flatQ], by simp, ?_, fun h => absurd rfl h⟩
    rw [twQ, if_neg hc, Finset.length_toList]
    rfl

theorem flatQ_map {α β : Type*} (f : α → β) :
    ∀ Q : List (α × α × α × α),
      flatQ (Q.map (fun x => (f x.1, f x.2.1, f x.2.2.1, f x.2.2.2))) = (flatQ Q).map f
  | [] => rfl
  | x :: Q => by
    rw [List.map_cons, flatQ_cons, flatQ_cons, flatQ_map f Q, List.map_append]
    rfl

/-- Lift shape quads to squares of `QL` (one square per shape). -/
theorem lift_shapes (QL : List Quad) (K : Finset (ℤ × ℤ)) (hK : ∀ z ∈ K, ∃ q ∈ QL, ish q = z)
    (Qz : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))) (Rmz : List (ℤ × ℤ))
    (hP : K.toList.Perm (flatQ Qz ++ Rmz)) :
    ∃ (QQ : List (Quad × Quad × Quad × Quad)) (QL' : List Quad), QL.Perm (flatQ QQ ++ QL') ∧
      QQ.length = Qz.length ∧ ∀ x ∈ QQ, (ish x.1, ish x.2.1, ish x.2.2.1, ish x.2.2.2) ∈ Qz := by
  classical
  let sq : ℤ × ℤ → Quad := fun z => (QL.find? (fun q => decide (ish q = z))).getD (0, 0, 0, 0)
  have hsq : ∀ z ∈ K, sq z ∈ QL ∧ ish (sq z) = z := by
    intro z hz
    obtain ⟨q, hq, hqz⟩ := hK z hz
    have hs : (QL.find? (fun q => decide (ish q = z))).isSome :=
      List.find?_isSome.2 ⟨q, hq, by simpa using hqz⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
    have h1 := List.mem_of_find?_eq_some hr
    have h2 := List.find?_some hr
    simp only [sq, hr, Option.getD_some]
    exact ⟨h1, by simpa using h2⟩
  have hmemK : ∀ z ∈ flatQ Qz, z ∈ K := fun z hz =>
    Finset.mem_toList.1 (hP.symm.subset (List.mem_append_left _ hz))
  have hnd : (flatQ Qz).Nodup :=
    (hP.nodup_iff.1 K.nodup_toList).sublist (List.sublist_append_left _ _)
  have hfl := flatQ_map sq Qz
  have hnd' : (flatQ (Qz.map (fun x => (sq x.1, sq x.2.1, sq x.2.2.1, sq x.2.2.2)))).Nodup := by
    rw [hfl]
    refine hnd.map_on (fun x hx y hy hxy => ?_)
    rw [← (hsq x (hmemK x hx)).2, ← (hsq y (hmemK y hy)).2, hxy]
  have hsub : flatQ (Qz.map (fun x => (sq x.1, sq x.2.1, sq x.2.2.1, sq x.2.2.2))) ⊆ QL := by
    intro q hq
    rw [hfl] at hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
    exact (hsq z (hmemK z hz)).1
  obtain ⟨l, hl1, hl2⟩ := hnd'.subperm hsub
  obtain ⟨l', hl'⟩ := hl2.exists_perm_append
  refine ⟨Qz.map (fun x => (sq x.1, sq x.2.1, sq x.2.2.1, sq x.2.2.2)), l',
    hl'.trans (hl1.append_right _), by simp, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have m : ∀ z ∈ [y.1, y.2.1, y.2.2.1, y.2.2.2], z ∈ K := fun z hz =>
    hmemK z (List.mem_flatMap.2 ⟨y, hy, hz⟩)
  have e : (ish (sq y.1), ish (sq y.2.1), ish (sq y.2.2.1), ish (sq y.2.2.2)) = y := by
    rw [(hsq _ (m _ (by simp))).2, (hsq _ (m _ (by simp))).2, (hsq _ (m _ (by simp))).2,
      (hsq _ (m _ (by simp))).2]
  show (ish (sq y.1), ish (sq y.2.1), ish (sq y.2.2.1), ish (sq y.2.2.2)) ∈ Qz
  rw [e]
  exact hy

/-- Every odd non-block shape of `Rest` is the shape of a leftover of the shape pairing. -/
theorem oddNB_in_QL (F' Rest : List Quad) (hF : ∀ q ∈ F', IsBlk q) (hR : ∀ q ∈ Rest, SqN q)
    (QP : List (Quad × Quad)) (QL : List Quad) (hU : (F' ++ Rest).Perm (flatP QP ++ QL))
    (hkey : ∀ p ∈ QP, ish p.1 = ish p.2) : ∀ z ∈ oddNB Rest, ∃ q ∈ QL, ish q = z := by
  intro z hz
  have hodd := mem_oddKeys.1 hz
  have hz12 : z ≠ (1, 2) := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1
      (List.mem_toFinset.1 (Finset.mem_filter.1 (show z ∈ oddKeys _ from hz)).1)
    obtain ⟨hqR, hnb⟩ := List.mem_filter.1 hq
    intro h
    have hnb' : ¬ IsBlk q := by simpa [nonBlk] using hnb
    apply hnb'
    obtain ⟨hs, -, -⟩ := hR q hqR
    simp only [ish, Prod.mk.injEq] at h
    exact ⟨hs, by omega, by omega⟩
  have c1 : ((F' ++ Rest).map ish).count z = ((Rest.filter nonBlk).map ish).count z := by
    have hp := (List.filter_append_perm nonBlk Rest).map ish
    have e1 : (F'.map ish).count z = 0 := List.count_eq_zero.2 (fun h => by
      obtain ⟨q, hq, hqz⟩ := List.mem_map.1 h; exact hz12 (hqz ▸ blk_ish (hF q hq)))
    have e2 : ((Rest.filter (fun q => !nonBlk q)).map ish).count z = 0 :=
      List.count_eq_zero.2 (fun h => by
        obtain ⟨q, hq, hqz⟩ := List.mem_map.1 h
        have hb : IsBlk q := by simpa [nonBlk] using (List.mem_filter.1 hq).2
        exact hz12 (hqz ▸ blk_ish hb))
    have e3 := hp.count_eq z
    simp only [List.map_append, List.count_append] at e3 ⊢
    omega
  have c2 := (hU.map ish).count_eq z
  simp only [List.map_append, List.count_append] at c2 c1
  have c3 : ((flatP QP).map ish).count z % 2 = 0 := count_pairs_even ish z QP hkey
  have : 0 < (QL.map ish).count z := by omega
  obtain ⟨q, hq, hqz⟩ := List.mem_map.1 (List.count_pos_iff.1 this)
  exact ⟨q, hq, hqz⟩

/-- Quad conditions of `cancel_quads` from a shape quad of normalised squares. -/
theorem quad_of_shapes {a b c d : Quad} (ha : SqN a) (hb : SqN b) (hc : SqN c) (hd : SqN d)
    (h : IsQuad shP shQ (ish a, ish b, ish c, ish d)) :
    IsSq a ∧ IsSq b ∧ IsSq c ∧ IsSq d ∧ (ish b).1 = (ish a).1 ∧ (ish c).1 = (ish a).1 ∧
      (ish d).1 = (ish a).1 ∧ (ish a).2 + (ish b).2 = (ish c).2 + (ish d).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨ia, a1, a2⟩ := ha
  obtain ⟨ib, b1, b2⟩ := hb
  obtain ⟨ic, c1, c2⟩ := hc
  obtain ⟨id, d1, d2⟩ := hd
  simp only [shP, shQ, ish] at h1 h2 h3 h4
  have ea := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (a.2.1 : ℤ) - a.1 by omega)
  have eb := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (b.2.1 : ℤ) - b.1 by omega)
  have ec := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (c.2.1 : ℤ) - c.1 by omega)
  have ed := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (d.2.1 : ℤ) - d.1 by omega)
  have fa := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (a.2.2.1 : ℤ) - a.1 by omega)
  have fb := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (b.2.2.1 : ℤ) - b.1 by omega)
  have fc := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (c.2.2.1 : ℤ) - c.1 by omega)
  have fd := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (d.2.2.1 : ℤ) - d.1 by omega)
  refine ⟨ia, ib, ic, id, ?_, ?_, ?_, ?_⟩ <;> simp only [ish] <;> omega

/-- The gadgets of quads of key pairs. -/
theorem g4_flat : ∀ GQ : List G4,
    GQ.flatMap (fun p => (g4List p).flatMap (fun g => gadNums g.1 g.2)) =
      (flatP (flatP GQ)).flatMap (fun g => gadNums g.1 g.2)
  | [] => rfl
  | p :: GQ => by
    rw [List.flatMap_cons, g4_flat GQ]
    simp [flatP, g4List]

theorem gad_split4 (gads : List (Tile × ℕ)) (hg : ∀ g ∈ gads, GOk g ∧ g.1.typ ∈ tyAll)
    (hst : 2 ≤ cntTy gads typStar) :
    ∃ (G1 G2 G3 Gl : List (Tile × ℕ)) (GP1 : List ((Tile × ℕ) × (Tile × ℕ))) (s1 s2 : Tile × ℕ),
      gmS gads = gmS G1 + gmS G2 + gmS G3 + gmS (flatP GP1) + gmS Gl + gmS [s1, s2] ∧
      gads.length = G1.length + G2.length + G3.length + 2 * GP1.length + Gl.length + 2 ∧
      G1.length = cntTy gads typAB1 ∧ G2.length = cntTy gads typAB2 ∧
      G3.length = cntTy gads typAB3 ∧
      (∀ g ∈ G1, GOk g ∧ g.1.typ = typAB1) ∧ (∀ g ∈ G2, GOk g ∧ g.1.typ = typAB2) ∧
      (∀ g ∈ G3, GOk g ∧ g.1.typ = typAB3) ∧
      (∀ p ∈ GP1, GOk p.1 ∧ GOk p.2 ∧ p.1.1.typ = p.2.1.typ) ∧
      (∀ p ∈ GP1, p.1.1.typ ∈ tyAll ∧ p.1.1.typ ≠ typAB1 ∧ p.1.1.typ ≠ typAB2 ∧
        p.1.1.typ ≠ typAB3) ∧
      (Gl.map (fun g => g.1.typ)).Nodup ∧
      (∀ g ∈ Gl, GOk g ∧ g.1.typ ∈ tyAll ∧ g.1.typ ≠ typAB1 ∧ g.1.typ ≠ typAB2 ∧
        g.1.typ ≠ typAB3) ∧
      GOk s1 ∧ GOk s2 ∧ s1.1.typ = typStar ∧ s2.1.typ = typStar := by
  unfold cntTy at *
  have dis : ∀ T T' : (Fin 4 → ℤ) × (Fin 4 → ℤ), T ≠ T' → ∀ x : Tile × ℕ,
      decide (x.1.typ = T) = true → decide (x.1.typ = T') = false := by
    intro T T' h x hx; simp only [decide_eq_true_eq] at hx; simp [hx, h]
  obtain ⟨n12, n13, n23, ns1, ns2, ns3⟩ := typ_ne
  obtain ⟨G1, r1, hp1, hl1, hk1, hc1⟩ :=
    lz_extract gads (fun g => decide (g.1.typ = typAB1)) _ le_rfl
  obtain ⟨G2, r2, hp2, hl2, hk2, hc2⟩ :=
    lz_extract r1 (fun g => decide (g.1.typ = typAB2))
      (gads.countP (fun g => decide (g.1.typ = typAB2))) (by rw [hc1 _ (dis _ _ n12)])
  obtain ⟨G3, Gn, hp3, hl3, hk3, hc3⟩ :=
    lz_extract r2 (fun g => decide (g.1.typ = typAB3))
      (gads.countP (fun g => decide (g.1.typ = typAB3)))
      (by rw [hc2 _ (dis _ _ n23), hc1 _ (dis _ _ n13)])
  have e1 : G1.countP (fun g => decide (g.1.typ = typAB1)) = G1.length :=
    List.countP_eq_length.2 hk1
  have e2 : G2.countP (fun g => decide (g.1.typ = typAB2)) = G2.length :=
    List.countP_eq_length.2 hk2
  have e3 : G3.countP (fun g => decide (g.1.typ = typAB3)) = G3.length :=
    List.countP_eq_length.2 hk3
  have z1 : r1.countP (fun g => decide (g.1.typ = typAB1)) = 0 :=
    countP_zero_of_perm _ hp1 (by omega)
  have z1' : Gn.countP (fun g => decide (g.1.typ = typAB1)) = 0 := by
    have := hp2.countP_eq (fun g => decide (g.1.typ = typAB1))
    have h3 := hp3.countP_eq (fun g => decide (g.1.typ = typAB1))
    simp only [List.countP_append] at this h3; omega
  have z2 : Gn.countP (fun g => decide (g.1.typ = typAB2)) = 0 := by
    have := hc1 _ (dis _ _ n12)
    have h2 := hp2.countP_eq (fun g => decide (g.1.typ = typAB2))
    have h3 := hp3.countP_eq (fun g => decide (g.1.typ = typAB2))
    simp only [List.countP_append] at h2 h3; omega
  have z3 : Gn.countP (fun g => decide (g.1.typ = typAB3)) = 0 := by
    have := hc2 _ (dis _ _ n23); have := hc1 _ (dis _ _ n13)
    have h3 := hp3.countP_eq (fun g => decide (g.1.typ = typAB3))
    simp only [List.countP_append] at h3; omega
  have zs : Gn.countP (fun g => decide (g.1.typ = typStar)) =
      gads.countP (fun g => decide (g.1.typ = typStar)) := by
    rw [hc3 _ (dis _ _ (Ne.symm ns3)), hc2 _ (dis _ _ (Ne.symm ns2)),
      hc1 _ (dis _ _ (Ne.symm ns1))]
  -- membership
  have mG1 : ∀ g ∈ G1, g ∈ gads := fun g h => hp1.symm.subset (List.mem_append_left _ h)
  have mr1 : ∀ g ∈ r1, g ∈ gads := fun g h => hp1.symm.subset (List.mem_append_right _ h)
  have mG2 : ∀ g ∈ G2, g ∈ gads := fun g h => mr1 g (hp2.symm.subset (List.mem_append_left _ h))
  have mr2 : ∀ g ∈ r2, g ∈ gads := fun g h => mr1 g (hp2.symm.subset (List.mem_append_right _ h))
  have mG3 : ∀ g ∈ G3, g ∈ gads := fun g h => mr2 g (hp3.symm.subset (List.mem_append_left _ h))
  have mGn : ∀ g ∈ Gn, g ∈ gads := fun g h => mr2 g (hp3.symm.subset (List.mem_append_right _ h))
  have nGn : ∀ g ∈ Gn, g.1.typ ≠ typAB1 ∧ g.1.typ ≠ typAB2 ∧ g.1.typ ≠ typAB3 := by
    intro g h
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
    · exact absurd z1' (List.countP_pos_iff.2 ⟨g, h, by simp [h']⟩).ne'
    · exact absurd z2 (List.countP_pos_iff.2 ⟨g, h, by simp [h']⟩).ne'
    · exact absurd z3 (List.countP_pos_iff.2 ⟨g, h, by simp [h']⟩).ne'
  -- key pairs of the non-AB gadgets
  obtain ⟨GP, Gl, hGperm, hGkey, hGnd⟩ := exists_key_pairs (fun g : Tile × ℕ => g.1.typ) Gn
  change Gn.Perm (flatP GP ++ Gl) at hGperm
  obtain ⟨hGPmem, hGLmem⟩ := mem_of_perm_flat hGperm
  have cS := lz_keypair_count (fun g : Tile × ℕ => g.1.typ) Gn GP Gl hGperm hGkey hGnd typStar
  obtain ⟨SP, GP1, hGP1, hSPlen, hSP, -⟩ :=
    lz_extract GP (fun p => decide (p.1.1.typ = typStar)) 1 (by omega)
  obtain ⟨sp, rfl⟩ := List.length_eq_one_iff.1 hSPlen
  have hsp : sp.1.1.typ = typStar := by simpa using hSP sp (by simp)
  have sSP : sp ∈ GP := hGP1.symm.subset (by simp)
  have sGP1 : ∀ p ∈ GP1, p ∈ GP := fun p h => hGP1.symm.subset (List.mem_append_right _ h)
  refine ⟨G1, G2, G3, Gl, GP1, sp.1, sp.2, ?_, ?_, hl1, hl2, hl3, ?_, ?_, ?_, ?_, ?_, hGnd, ?_,
    (hg _ (mGn _ (hGPmem sp sSP).1)).1, (hg _ (mGn _ (hGPmem sp sSP).2)).1, hsp,
    (hGkey sp sSP) ▸ hsp⟩
  · have a1 := gmS_perm hp1; have a2 := gmS_perm hp2; have a3 := gmS_perm hp3
    have a4 := gmS_perm hGperm; have a5 := gmS_perm (flatP_perm hGP1)
    simp only [gmS_append, flatP_append, flatP_single] at a1 a2 a3 a4 a5
    rw [a1, a2, a3, a4, a5]
    abel
  · have a1 := hp1.length_eq; have a2 := hp2.length_eq; have a3 := hp3.length_eq
    have a4 := hGperm.length_eq; have a5 := hGP1.length_eq
    simp only [List.length_append, flatP_len, List.length_cons, List.length_nil] at a1 a2 a3 a4 a5
    omega
  · intro g h; exact ⟨(hg g (mG1 g h)).1, by simpa using hk1 g h⟩
  · intro g h; exact ⟨(hg g (mG2 g h)).1, by simpa using hk2 g h⟩
  · intro g h; exact ⟨(hg g (mG3 g h)).1, by simpa using hk3 g h⟩
  · intro p h
    have m := hGPmem p (sGP1 p h)
    exact ⟨(hg _ (mGn _ m.1)).1, (hg _ (mGn _ m.2)).1, hGkey p (sGP1 p h)⟩
  · intro p h
    have m := hGPmem p (sGP1 p h)
    exact ⟨(hg _ (mGn _ m.1)).2, nGn _ m.1⟩
  · intro g h
    have m := hGLmem g h
    exact ⟨(hg g (mGn g m)).1, (hg g (mGn g m)).2, nGn g m⟩

/-! ## Lemma Z with quads -/

/-- **Node Z with quads**: `ZSpecW twQ c₁ c₂ c₃` for every target table `(310, c₁, c₂, c₃)` with
`22 ≤ c₁`, `21 ≤ c₂`, `21 ≤ c₃`. -/
theorem lemmaZ_q (c₁ c₂ c₃ : ℕ) (hTg : TargetSpecT c₁ c₂ c₃) (hc₁ : 22 ≤ c₁) (hc₂ : 21 ≤ c₂)
    (hc₃ : 21 ≤ c₃) : ZSpecW twQ c₁ c₂ c₃ := by
  intro gads blk0 Lad Fill Rest hg hsq hb0 hLad hFill hFl hLl hC hS hRest hR1 hlen hst h1 h2 h3
    hT
  have tc := targetSpec.1
  obtain ⟨G1, G2, G3, Gl, GP1, s1, s2, eG, lG, lG1, lG2, lG3, tG1, tG2, tG3, tGP, nGP, ndGl, tGl,
    ok1, ok2, st1, st2⟩ := gad_split4 gads hg hst
  rw [← lG1, ← lG2, ← lG3] at hT
  rw [← lG1] at h1
  rw [← lG2] at h2
  rw [← lG3] at h3
  have hGl : Gl.length ≤ 45 :=
    (lz_nodup_len (fun g : Tile × ℕ => g.1.typ) Gl _ ndGl (fun g hg' => by
      obtain ⟨-, a, b, c, d⟩ := tGl g hg'
      exact Finset.mem_filter.2 ⟨a, b, c, d⟩)).trans tc
  obtain ⟨Cl, hCp, hCc⟩ := hC
  -- facts on all squares
  have pLad : ∀ q ∈ Lad, SqN q ∧ sqP q = 1 := fun q h =>
    ⟨hsq q (by simp [h]), by have := hLad q h; unfold sqP; omega⟩
  have pRest : ∀ q ∈ Rest, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 1 :=
    fun q h => ⟨hsq q (by simp [h]), hRest q h⟩
  have pFill : ∀ q ∈ Fill, SqN q ∧ IsBlk q ∧ sqP q = 1 ∧ sqQ q = 2 := fun q h =>
    ⟨hsq q (by simp [h]), hFill q h, by have := (hFill q h).2.1; unfold sqP; omega,
      by have := (hFill q h).2.2; unfold sqQ; omega⟩
  -- the filler blocks: X blocks, xs block, three flip blocks, the rest `F'`
  obtain ⟨FX, Ft, rfl, lFX, lF⟩ := lz_splitAt Fill (Gl.length + 1) (by omega)
  obtain ⟨bx, Ft1, rfl, l1⟩ := lz_consAt Ft (by omega)
  obtain ⟨fb1, Ft2, rfl, l2⟩ := lz_consAt Ft1 (by omega)
  obtain ⟨fb2, Ft3, rfl, l3⟩ := lz_consAt Ft2 (by omega)
  obtain ⟨fb3, F', rfl, l4⟩ := lz_consAt Ft3 (by omega)
  have pF : ∀ q ∈ F', SqN q ∧ IsBlk q ∧ sqP q = 1 ∧ sqQ q = 2 := fun q h => pFill q (by simp [h])
  -- twin pairs among `U = F' ++ Rest`
  obtain ⟨QP, QL, hUperm, hQkey, hQnd⟩ := exists_key_pairs ish (F' ++ Rest)
  change (F' ++ Rest).Perm (flatP QP ++ QL) at hUperm
  have hQL := twin_count F' Rest (fun q h => (pF q h).2.1) QP QL hUperm hQkey hQnd
  -- the shape quads, lifted to the leftovers `QL`
  obtain ⟨Qz, Rmz, hZp, hZq, hZl, hZc⟩ := shape_extract Rest
  have hKQ := oddNB_in_QL F' Rest (fun q h => (pF q h).2.1) (fun q h => (pRest q h).1) QP QL
    hUperm hQkey
  obtain ⟨QQ, QL', hQLp, hQQl, hQQs⟩ := lift_shapes QL (oddNB Rest) hKQ Qz Rmz hZp
  have hKlen : twinlessNB Rest = 4 * Qz.length + Rmz.length := by
    have := hZp.length_eq
    rw [Finset.length_toList, List.length_append, flatQ_len] at this
    exact this
  -- pair-pairs of the non-AB key pairs
  obtain ⟨PP, PL, hPperm, hPkey, hPnd⟩ :=
    exists_key_pairs (fun p : (Tile × ℕ) × (Tile × ℕ) => p.1.1.typ) GP1
  change GP1.Perm (flatP PP ++ PL) at hPperm
  obtain ⟨mPP, mPL⟩ := mem_of_perm_flat hPperm
  have hPL : PL.length ≤ 45 :=
    (lz_nodup_len (fun p : (Tile × ℕ) × (Tile × ℕ) => p.1.1.typ) PL _ hPnd (fun p hp => by
      obtain ⟨a, b, c, d⟩ := nGP p (mPL p hp)
      exact Finset.mem_filter.2 ⟨a, b, c, d⟩)).trans tc
  have lP := hPperm.length_eq
  simp only [List.length_append, flatP_len] at lP
  obtain ⟨PPu, PPr, rfl, lPPu, lPPr⟩ := lz_splitAt PP (min Qz.length PP.length) (by omega)
  obtain ⟨QQu, QQr, rfl, lQQu, lQQr⟩ := lz_splitAt QQ PPu.length (by
    simp only [List.length_append] at lPPu; omega)
  have mGP1 : ∀ p ∈ flatP PPr ++ PL, p ∈ GP1 := by
    intro p h
    refine hPperm.symm.subset ?_
    rw [flatP_append, List.append_assoc]
    exact List.mem_append_right _ h
  have tGP' : ∀ p ∈ flatP PPr ++ PL, GOk p.1 ∧ GOk p.2 ∧ p.1.1.typ = p.2.1.typ :=
    fun p h => tGP p (mGP1 p h)
  have lGP' : (flatP PPr ++ PL).length = PPr.length * 2 + PL.length := by
    simp only [List.length_append, flatP_len]; ring
  -- the count: the remaining non-AB key pairs are at most the twin pairs
  have lU := hUperm.length_eq
  simp only [List.length_append, flatP_len] at lU
  simp only [List.length_append, List.length_cons] at hlen lG lF
  have hQLl := hQLp.length_eq
  simp only [List.length_append, flatQ_len] at hQLl
  have hkey : (flatP PPr ++ PL).length ≤ QP.length := by
    rw [lGP']
    by_cases hc : Qz.length ≤ (PPu ++ PPr).length
    · simp only [List.length_append] at lPPu lP hc
      omega
    · have hne : Qz ≠ [] := by
        intro h; rw [h] at hc; simp at hc
      have hc91 := hZc hne
      simp only [List.length_append] at lPPu lP hc
      omega
  obtain ⟨QPc, QPs, rfl, lQc, lQs⟩ := lz_splitAt QP (flatP PPr ++ PL).length hkey
  have pU : ∀ q ∈ F' ++ Rest, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 2 := by
    intro q h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a, -, b, c⟩ := pF q h; exact ⟨a, by omega, by omega, by omega⟩
    · obtain ⟨a, b, c, d⟩ := pRest q h; exact ⟨a, b, c, by omega⟩
  obtain ⟨mQP, mQL⟩ := mem_of_perm_flat hUperm
  -- exact cancellation of the remaining non-AB pairs
  obtain ⟨gsC, okC, sumC, permC⟩ := cancel_pairs (flatP PPr ++ PL) QPc lQc.symm tGP'
    (fun p hp => by
      have hp' : p ∈ QPc ++ QPs := List.mem_append_left _ hp
      exact ⟨(pU _ (mQP p hp').1).1.1, (pU _ (mQP p hp').2).1.1, hQkey p hp'⟩)
  -- the quads
  have mQQ : ∀ q ∈ flatQ (QQu ++ QQr), q ∈ F' ++ Rest := fun q h =>
    mQL q (hQLp.symm.subset (List.mem_append_left _ h))
  obtain ⟨gsQ, okQ, sumQ, permQ⟩ := cancel_quads PPu QQu (by omega)
    (fun p hp => by
      have hp' : p ∈ PPu ++ PPr := List.mem_append_left _ hp
      have k : p.1.1.1.typ = p.2.1.1.typ := hPkey p hp'
      obtain ⟨a1, a2, a3⟩ := tGP p.1 (mPP p hp').1
      obtain ⟨b1, b2, b3⟩ := tGP p.2 (mPP p hp').2
      exact ⟨a1, a2, b1, b2, a3.symm, k.symm, (b3.symm.trans k.symm)⟩)
    (fun x hx => by
      have hx' : x ∈ QQu ++ QQr := List.mem_append_left _ hx
      have m : ∀ q ∈ [x.1, x.2.1, x.2.2.1, x.2.2.2], SqN q := fun q hq =>
        (pU q (mQQ q (List.mem_flatMap.2 ⟨x, hx', hq⟩))).1
      exact quad_of_shapes (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) (m _ (by simp))
        (hZq _ (hQQs x hx')))
  -- the ladder: 11 one-squares per family
  obtain ⟨L1, Lt, rfl, lL1, lLt⟩ := lz_splitAt Lad 11 (by omega)
  obtain ⟨L2, Lt2, rfl, lL2, lLt2⟩ := lz_splitAt Lt 11 (by omega)
  obtain ⟨L3, L', rfl, lL3, lL'⟩ := lz_splitAt Lt2 11 (by omega)
  -- the AB gadgets: rung-0 gadget, flip gadgets, the rest
  obtain ⟨gr0, G1a, rfl, lg1⟩ := lz_consAt G1 (by omega)
  obtain ⟨gb1, G1', rfl, lg2⟩ := lz_consAt G1a (by omega)
  obtain ⟨gb2, G2', rfl, lg3⟩ := lz_consAt G2 (by omega)
  obtain ⟨gb3, G3', rfl, lg4⟩ := lz_consAt G3 (by omega)
  -- the other absorber squares
  obtain ⟨O1, Ot, hO, lO1, lOt⟩ := lz_splitAt (L' ++ (flatQ QQr ++ QL') ++ flatP QPs)
    (G1'.length - 11) (by simp only [List.length_append, flatP_len, flatQ_len]; omega)
  simp only [List.length_append, flatP_len, flatQ_len] at lOt
  obtain ⟨O2, O3, hO', lO2, lO3⟩ := lz_splitAt Ot (G2'.length - 11) (by omega)
  have lOs := congrArg List.length hO
  simp only [List.length_append, flatP_len, flatQ_len] at lOs
  have hQall : (L1 ++ O1 ++ (L2 ++ O2) ++ (L3 ++ O3)).Perm
      ((L1 ++ (L2 ++ (L3 ++ L'))) ++ ((flatQ QQr ++ QL') ++ flatP QPs)) := by
    refine List.perm_iff_count.2 (fun a => ?_)
    have c1 := congrArg (List.count a) hO
    have c2 := congrArg (List.count a) hO'
    simp only [List.count_append] at c1 c2 ⊢
    omega
  have hPU : (F' ++ Rest).Perm
      ((flatP QPc ++ flatQ QQu) ++ ((flatQ QQr ++ QL') ++ flatP QPs)) := by
    refine hUperm.trans (List.perm_iff_count.2 (fun a => ?_))
    have c := List.perm_iff_count.1 hQLp a
    simp only [flatP_append, flatQ_append, List.count_append] at c ⊢
    omega
  have mW : ∀ q ∈ (flatQ QQr ++ QL') ++ flatP QPs, q ∈ F' ++ Rest := fun q h =>
    hPU.symm.subset (List.mem_append_right _ h)
  have hsubW : ((flatQ QQr ++ QL') ++ flatP QPs).Subperm (F' ++ Rest) :=
    (List.sublist_append_right (flatP QPc ++ flatQ QQu) _).subperm.trans hPU.symm.subperm
  have pW : ∀ q ∈ (L1 ++ (L2 ++ (L3 ++ L'))) ++ ((flatQ QQr ++ QL') ++ flatP QPs),
      SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 := by
    intro q h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a, b⟩ := pLad q h; exact ⟨a, by omega, by omega⟩
    · obtain ⟨a, b, c, -⟩ := pU q (mW q h); exact ⟨a, b, c⟩
  -- the singles and their targets
  have hXok : ∀ p ∈ (s1, bx) :: (Gl ++ [s2]).zip FX, GOk p.1 ∧ IsBlk p.2 := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨ok1, (pFill bx (by simp)).2.1⟩
    · have hm := List.of_mem_zip hp
      refine ⟨?_, (pFill p.2 (by simp [hm.2])).2.1⟩
      rcases List.mem_append.1 hm.1 with h | h
      · exact (tGl _ h).1
      · rw [List.mem_singleton.1 h]; exact ok2
  have hTX : ∀ f4 : Bool, ∀ b, |basisCoord (-((((Gl ++ [s2]).zip FX).map
      (fun p => dX p false)).sum + dX (s1, bx) f4)) b| ≤
        (![310, (c₁ : ℤ), (c₂ : ℤ), (c₃ : ℤ)] : Fin 4 → ℤ) b := by
    intro f4 b
    have e : (((Gl ++ [s2]).zip FX).map (fun p => dX p false)).sum + dX (s1, bx) f4 =
        ((Gl.map (fun g => (g.1.typ, false))).map (fun y => defX y.1 y.2)).sum +
          defX typStar false + defX typStar f4 := by
      rw [M3I.sum_dX_zip _ _ (by simp; omega) (fun q h => (pFill q (by simp [h])).2.1),
        M3I.dX_blk (s1, bx) (pFill bx (by simp)).2.1 f4]
      simp [List.map_map, st1, st2, Function.comp_def]
    obtain ⟨b0, b1', b2', b3'⟩ := hTg (Gl.map (fun g => (g.1.typ, false))) false f4
      (by simpa [List.map_map, Function.comp_def] using ndGl)
      (by
        intro y hy
        obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hy
        exact (tGl g hg').2)
    rw [e]
    fin_cases b
    exacts [b0, b1', b2', b3']
  -- the absorber
  obtain ⟨gsA, okA, sumA, eA⟩ := absorb_m3 ((Gl ++ [s2]).zip FX) (s1, bx) (gb1, fb1) (gb2, fb2)
    (gb3, fb3) (gr0, blk0) G1' G2' G3' (L1 ++ O1) (L2 ++ O2) (L3 ++ O3)
    ![310, (c₁ : ℤ), (c₂ : ℤ), (c₃ : ℤ)]
    hXok st1
    ⟨(tG1 gb1 (by simp)).1, (tG1 gb1 (by simp)).2, (pFill fb1 (by simp)).2.1⟩
    ⟨(tG1 gr0 (by simp)).1, (tG1 gr0 (by simp)).2, hb0⟩
    ⟨(tG2 gb2 (by simp)).1, (tG2 gb2 (by simp)).2, (pFill fb2 (by simp)).2.1⟩
    ⟨(tG3 gb3 (by simp)).1, (tG3 gb3 (by simp)).2, (pFill fb3 (by simp)).2.1⟩
    (fun g h => tG1 g (by simp [h])) (fun g h => tG2 g (by simp [h]))
    (fun g h => tG3 g (by simp [h]))
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)
    (fun q h => pW q (hQall.subset h))
    (by
      rw [(hQall.map sqP).countP_eq, List.map_append, List.countP_append, List.countP_map,
        List.countP_map]
      have z : (L1 ++ (L2 ++ (L3 ++ L'))).countP ((fun x => decide (10 < x)) ∘ sqP) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        simp [(pLad q hq).2]
      have s := hsubW.countP_le ((fun x => decide (10 < x)) ∘ sqP)
      have zF : F'.countP ((fun x => decide (10 < x)) ∘ sqP) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        simp [(pF q hq).2.2.1]
      have hRf : Rest.countP ((fun x => decide (10 < x)) ∘ sqP) ≤ 1 := by
        rw [List.countP_eq_length_filter]; exact hR1
      simp only [List.countP_append] at s z ⊢
      omega)
    (by
      have : (L1.map sqP).count 1 = 11 := by
        rw [← lL1, ← List.length_map (f := sqP)]
        exact List.count_eq_length.2 (fun b hb => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb; exact ((pLad q (by simp [hq])).2).symm)
      rw [List.map_append, List.count_append]; omega)
    (by
      have : (L2.map sqP).count 1 = 11 := by
        rw [← lL2, ← List.length_map (f := sqP)]
        exact List.count_eq_length.2 (fun b hb => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb; exact ((pLad q (by simp [hq])).2).symm)
      rw [List.map_append, List.count_append]; omega)
    (by
      have : (L3.map sqP).count 1 = 11 := by
        rw [← lL3, ← List.length_map (f := sqP)]
        exact List.count_eq_length.2 (fun b hb => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb; exact ((pLad q (by simp [hq])).2).symm)
      rw [List.map_append, List.count_append]; omega)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)
    ⟨Cl, ((flatQ QQr ++ QL') ++ flatP QPs).map sqQ, hCc, by rw [hCp.sum_eq]; simp, by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have := (pU q (mW q hq)).2.2.2
      rw [hCp.sum_eq, List.sum_cons]; omega, by
      refine ((hQall.map sqQ).cons 1).trans ?_
      rw [List.map_append, ← List.cons_append]
      exact hCp.symm.append_right _⟩
    hTX
    (by
      have hn : 310 ≤ 1 + (List.map sqQ (L1 ++ O1 ++ (L2 ++ O2) ++ (L3 ++ O3))).sum := by
        rw [(hQall.map sqQ).sum_eq, List.map_append, List.sum_append]; omega
      show (310 : ℤ) ≤ _
      exact_mod_cast hn)
    (by show ((c₁ : ℕ) : ℤ) ≤ _; simp only [List.length_append]; push_cast; omega)
    (by show ((c₂ : ℕ) : ℤ) ≤ _; simp only [List.length_append]; push_cast; omega)
    (by show ((c₃ : ℕ) : ℤ) ≤ _; simp only [List.length_append]; push_cast; omega)
  refine ⟨gsA ++ gsC ++ gsQ, ?_, ?_, ?_⟩
  · intro g hg'
    rcases List.mem_append.1 hg' with h | h
    · rcases List.mem_append.1 h with h | h
      exacts [okA g h, okC g h]
    · exact okQ g h
  · rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sumA, sumC, sumQ,
      add_zero, add_zero]
  · rw [List.flatMap_append, List.flatMap_append, ← Multiset.coe_eq_coe, ← Multiset.coe_add,
      ← Multiset.coe_add, eA, Multiset.coe_eq_coe.2 permC, Multiset.coe_eq_coe.2 permQ,
      ← Multiset.coe_add, ← Multiset.coe_add, gm_pairs, sm_pairs, g4_flat]
    change _ + (gmS _ + smS _) = gmS _ + smS _
    have q1 := pmS_zip (Gl ++ [s2]) FX (by simp; omega)
    have q2 := smS_perm hPU
    have q3 := congrArg smS hO
    have q4 := congrArg smS hO'
    have q5 := gmS_perm (flatP_perm hPperm)
    simp only [pmS_cons, pmS_nil, gmS_append, gmS_cons, gmS_nil, smS_append, smS_cons,
      flatP_append, add_zero] at eG q1 q2 q3 q4 q5 ⊢
    rw [eG]
    refine Multiset.ext.2 fun a => ?_
    have c1 := congrArg (Multiset.count a) q1
    have c2 := congrArg (Multiset.count a) q2
    have c3 := congrArg (Multiset.count a) q3
    have c4 := congrArg (Multiset.count a) q4
    have c5 := congrArg (Multiset.count a) q5
    simp only [Multiset.count_add] at c1 c2 c3 c4 c5 ⊢
    omega

/-- **The M3 table instance** (`targetSpec`): `ZSpecW twQ 221 105 93`. -/
theorem lemmaZ_q_m3 : ZSpecW twQ 221 105 93 :=
  lemmaZ_q 221 105 93
    (fun Y s1 s2 h1 h2 => by have := targetSpec.2 Y s1 s2 h1 h2; exact_mod_cast this) (by norm_num) (by norm_num) (by norm_num)

end M4ZQ
end PowerProducts

#print axioms PowerProducts.M4ZQ.lemmaZ_q
#print axioms PowerProducts.M4ZQ.lemmaZ_q_m3
