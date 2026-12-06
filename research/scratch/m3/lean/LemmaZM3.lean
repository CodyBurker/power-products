import PowerProducts.M3Interfaces
import PowerProducts.M3Specs
import PowerProducts.LemmaZ
import PowerProducts.GadCounts
import PowerProducts.Twinless

/-!
# Node Z of M3: the balance lemma `lemmaZ_m3` (`research/m3_proof.md` §2.6)

Scratch file (not part of the Lake library). Proves `M3I.ZSpec` (definitions from
`PowerProducts/M3Interfaces.lean`), using the target table `targetSpec : M3I.TargetSpec`
(`PowerProducts/M3Specs.lean`).

Reused library lemmas: `exists_key_pairs`, `lz_extract`, `lz_keypair_count`, `lz_nodup_len`,
`lz_splitAt`, `lz_consAt`, `flatP*`, `gmS`/`smS`/`pmS` (LemmaZ.lean), `cancel_pairs`,
`plus_gadgets` (Cancel.lean), `absorb` (Absorb.lean), `parity_fix` (AbsorbRich.lean),
`mkW*`, `dX`, `blk_cu`, `blk_cv` (AbsorbAll.lean), `Complete.exists_signs`, `exists_signs_perm`
(Signs.lean), `complete_cons`, `complete_append_of_le` (Twinless.lean),
`length_eq_card_oddKeys`, `card_oddKeys_append_le` (TwinlessLag.lean).
-/

namespace PowerProducts
namespace M3I



/-! ## Lemma 11: small coefficient lists are complete -/

theorem complete_ones (k : ℕ) : Complete (List.replicate k 1) := by
  induction k with
  | zero => trivial
  | succ k ih => rw [List.replicate_succ]; exact ⟨by simp, ih⟩

theorem length_le_sum_of_pos (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.sum_cons]
    have := ih h.2
    omega

/-- Transport of signs from a complete permutation. -/
theorem signs_of_perm_complete {l C : List ℕ} (hp : l.Perm C) (hC : Complete C) (t : ℤ)
    (ht : |t| ≤ (l.sum : ℤ)) (hpar : t ≡ (l.sum : ℤ) [ZMOD 2]) :
    ∃ s : List Bool, s.length = l.length ∧ sgnSum s l = t :=
  exists_signs_perm hp t (hC.exists_signs t (by rwa [← hp.sum_eq]) (by rwa [← hp.sum_eq]))

/-- Signs for a coefficient list in `[1, 20]` with at most one entry above 10, at least 11 ones
and at least 20 entries (Lemma 11: `C_b = [x*] ++ O_b ++ B₁`). -/
theorem signs_small (l : List ℕ) (h1 : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 20)
    (hbig : l.countP (fun x => 10 < x) ≤ 1) (hones : 11 ≤ l.count 1) (hlen : 20 ≤ l.length)
    (t : ℤ) (ht : |t| ≤ (l.sum : ℤ)) (hpar : t ≡ (l.sum : ℤ) [ZMOD 2]) :
    ∃ s : List Bool, s.length = l.length ∧ sgnSum s l = t := by
  have hsub : (List.replicate 11 1).Sublist l := List.replicate_sublist_iff.2 hones
  obtain ⟨rest, hrest⟩ := hsub.exists_perm_append
  obtain ⟨big, small, hrs, hB, hS⟩ : ∃ big small : List ℕ, rest.Perm (big ++ small) ∧
      (∀ x ∈ big, 10 < x) ∧ (∀ x ∈ small, x ≤ 10) :=
    ⟨rest.filter (fun x => 10 < x), rest.filter (fun x => !decide (10 < x)),
      (List.filter_append_perm _ rest).symm,
      fun x hx => by simpa using (List.mem_filter.1 hx).2,
      fun x hx => by simpa using (List.mem_filter.1 hx).2⟩
  have hP : l.Perm (big ++ (small ++ List.replicate 11 1)) := by
    refine hrest.trans ((hrs.append_left _).trans ?_)
    exact List.perm_iff_count.2 (fun a => by simp only [List.count_append]; omega)
  have hmem : ∀ x ∈ big ++ small, 1 ≤ x ∧ x ≤ 20 := fun x hx =>
    h1 x (hP.symm.subset (by
      rcases List.mem_append.1 hx with h | h <;> simp [h]))
  have hbl : big.length ≤ 1 := by
    have h2 := hP.countP_eq (fun x => 10 < x)
    have h3 : big.countP (fun x => 10 < x) = big.length :=
      List.countP_eq_length.2 (fun x hx => by simpa using hB x hx)
    simp only [List.countP_append] at h2
    omega
  have hlr : l.length = big.length + small.length + 11 := by
    rw [hP.length_eq]; simp only [List.length_append, List.length_replicate]; omega
  have hCs : Complete (small ++ List.replicate 11 1) :=
    complete_append_of_le (complete_ones 11) (by
      intro x hx; have := hS x hx; simp only [List.sum_replicate, smul_eq_mul]; omega)
  have hss : small.length ≤ small.sum :=
    length_le_sum_of_pos small (fun x hx => (hmem x (List.mem_append_right _ hx)).1)
  rcases big with _ | ⟨x, _ | ⟨y, tl⟩⟩
  · exact signs_of_perm_complete hP hCs t ht hpar
  · refine signs_of_perm_complete hP (complete_cons hCs ?_) t ht hpar
    have := (hmem x (by simp)).2
    show x ≤ (small ++ List.replicate 11 1).sum + 1
    rw [List.sum_append, List.sum_replicate, smul_eq_mul]
    simp only [List.length_cons, List.length_nil] at hlr
    omega
  · simp only [List.length_cons] at hbl; omega

/-! ## The absorber of M3 -/

theorem map_zip_snd {G : List (Tile × ℕ)} {Q : List Quad} (h : G.length = Q.length)
    (f : Quad → ℕ) : (G.zip Q).map (fun p : GS => f p.2) = Q.map f := by
  have : (G.zip Q).map (fun p : GS => f p.2) = ((G.zip Q).map Prod.snd).map f := by
    rw [List.map_map]; rfl
  rw [this, List.map_snd_zip h.ge]

theorem mkW_zip_cu_false {G : List (Tile × ℕ)} {Q : List Quad} (h : G.length = Q.length) :
    (mkW (G.zip Q) false).map WE.cu = Q.map sqQ := by
  rw [mkW_cu]; exact map_zip_snd h sqQ

theorem mkW_zip_cv_false {G : List (Tile × ℕ)} {Q : List Quad} (h : G.length = Q.length) :
    (mkW (G.zip Q) false).map WE.cv = Q.map sqP := by
  rw [mkW_cv]; exact map_zip_snd h sqP

theorem mkW_zip_cu_true {G : List (Tile × ℕ)} {Q : List Quad} (h : G.length = Q.length) :
    (mkW (G.zip Q) true).map WE.cu = Q.map sqP := by
  rw [mkW_cu]; exact map_zip_snd h sqP

theorem mkW_zip_cv_true {G : List (Tile × ℕ)} {Q : List Quad} (h : G.length = Q.length) :
    (mkW (G.zip Q) true).map WE.cv = Q.map sqQ := by
  rw [mkW_cv]; exact map_zip_snd h sqQ

theorem mkW_blk_cu (p : GS) (h : IsBlk p.2) (f : Bool) :
    (mkW [p] f).map WE.cu = [if f then 1 else 2] := by
  obtain ⟨-, h1, h2⟩ := h
  cases f <;> simp [mkW, WE.cu, h1, h2]

theorem mkW_blk_cv (p : GS) (h : IsBlk p.2) (f : Bool) :
    (mkW [p] f).map WE.cv = [if f then 2 else 1] := by
  obtain ⟨-, h1, h2⟩ := h
  cases f <;> simp [mkW, WE.cv, h1, h2]

theorem mkW_zip_ok {G : List (Tile × ℕ)} {Q : List Quad} {U V : Fin 4 → ℤ}
    (hG : ∀ g ∈ G, GOk g ∧ g.1.typ = (U, V)) (hQ : ∀ q ∈ Q, NormSq q) (sw : Bool) :
    ∀ e ∈ mkW (G.zip Q) sw, e.Ok ∧ e.HasType U V :=
  mkW_ok (fun p hp => by
    have := List.of_mem_zip hp
    exact ⟨(hG _ this.1).1, (hG _ this.1).2, hQ _ this.2⟩) sw

theorem blk_normSq {q : Quad} (h : IsBlk q) : NormSq q := ⟨h.1, by have := h.2.1; omega,
  by have := h.2.2; omega⟩

/-- **Absorber of M3** (Lemmas 10–12, `research/m3_proof.md` §2.6). Singles `xs :: X` with
blocks (signs `+,+`; `xs` a star gadget carrying the parity flip `f4`), flip blocks `b1, b2, b3`,
the rung-0 block `r0` (family AB1, e1 coefficient 1), and the gadget lists `G1, G2, G3` of the three
AB types with squares `Q1, Q2, Q3` (e1 coefficient = max side, other coefficient = min side). -/
theorem absorb_m3 (X : List GS) (xs b1 b2 b3 r0 : GS) (G1 G2 G3 : List (Tile × ℕ))
    (Q1 Q2 Q3 : List Quad) (T : Fin 4 → ℤ)
    (hX : ∀ p ∈ xs :: X, GOk p.1 ∧ IsBlk p.2)
    (hxs : xs.1.1.typ = typStar)
    (hb1 : GOk b1.1 ∧ b1.1.1.typ = typAB1 ∧ IsBlk b1.2)
    (hr0 : GOk r0.1 ∧ r0.1.1.typ = typAB1 ∧ IsBlk r0.2)
    (hb2 : GOk b2.1 ∧ b2.1.1.typ = typAB2 ∧ IsBlk b2.2)
    (hb3 : GOk b3.1 ∧ b3.1.1.typ = typAB3 ∧ IsBlk b3.2)
    (hG1 : ∀ g ∈ G1, GOk g ∧ g.1.typ = typAB1) (hG2 : ∀ g ∈ G2, GOk g ∧ g.1.typ = typAB2)
    (hG3 : ∀ g ∈ G3, GOk g ∧ g.1.typ = typAB3)
    (hl1 : G1.length = Q1.length) (hl2 : G2.length = Q2.length) (hl3 : G3.length = Q3.length)
    (hQ : ∀ q ∈ Q1 ++ Q2 ++ Q3, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20)
    (hbig : ((Q1 ++ Q2 ++ Q3).map sqP).countP (fun x => 10 < x) ≤ 1)
    (ho1 : 11 ≤ (Q1.map sqP).count 1) (ho2 : 11 ≤ (Q2.map sqP).count 1)
    (ho3 : 11 ≤ (Q3.map sqP).count 1)
    (hn1 : 20 ≤ Q1.length) (hn2 : 20 ≤ Q2.length) (hn3 : 20 ≤ Q3.length)
    (hE1 : ∃ C D : List ℕ, Complete C ∧ 1 ≤ C.sum ∧ (∀ x ∈ D, x ≤ C.sum + 1) ∧
      (1 :: (Q1 ++ Q2 ++ Q3).map sqQ).Perm (C ++ D))
    (hT : ∀ f4 : Bool, ∀ b,
      |basisCoord (-((X.map (fun p => dX p false)).sum + dX xs f4)) b| ≤ T b)
    (hT0 : T 0 ≤ 1 + ((Q1 ++ Q2 ++ Q3).map sqQ).sum)
    (hT1 : T 1 ≤ Q1.length + 3) (hT2 : T 2 ≤ Q2.length + 1) (hT3 : T 3 ≤ Q3.length + 1) :
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
      ((gs.flatMap QG.nums : List ℕ) : Multiset ℕ) =
        pmS (xs :: X) + pmS [b1, r0, b2, b3] + gmS (G1 ++ G2 ++ G3) + smS (Q1 ++ Q2 ++ Q3) := by
  set R1 := mkW [r0] true ++ mkW (G1.zip Q1) false with hR1
  set R2 := mkW (G2.zip Q2) true with hR2
  set R3 := mkW (G3.zip Q3) true with hR3
  set R0 : Fin 4 → ℤ := (X.map (fun p => dX p false)).sum with hR0
  obtain ⟨f1, f2, f3, f4, p0, p1, p2, p3⟩ := parity_fix (basisCoord (-R0) 0) (basisCoord (-R0) 1)
    (basisCoord (-R0) 2) (basisCoord (-R0) 3)
    ((R1.map WE.cu).sum + (R2.map WE.cv).sum + (R3.map WE.cv).sum) (R1.map WE.cv).sum
    (R2.map WE.cu).sum (R3.map WE.cu).sum
  -- the singles
  set Y : List ((Tile × ℕ) × Quad × Bool) :=
    X.map (fun p => (p.1, p.2, false)) ++ [(xs.1, xs.2, f4)] with hY
  obtain ⟨gsX, okX, sumX, permX⟩ := plus_gadgets Y (by
    intro y hy
    simp only [hY, List.mem_append, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨p, hp, rfl⟩ | rfl
    · exact ⟨(hX p (by simp [hp])).1, (hX p (by simp [hp])).2.1⟩
    · exact ⟨(hX xs (by simp)).1, (hX xs (by simp)).2.1⟩)
  set R : Fin 4 → ℤ := R0 + dX xs f4 with hRdef
  have hsumY : (Y.map (fun x => (if x.2.2 then (ish x.2.1).1 else (ish x.2.1).2) • x.1.1.typ.1 +
      (if x.2.2 then (ish x.2.1).2 else (ish x.2.1).1) • x.1.1.typ.2)).sum = R := by
    simp only [hY, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hRdef, hR0]
    rfl
  have ht : ∀ b, |basisCoord (-R) b| ≤ T b := hT f4
  have hd : ∀ b, basisCoord (-R) b = basisCoord (-R0) b -
      (if f4 then (![7, -4, 0, 1] : Fin 4 → ℤ) else ![8, -5, 0, 2]) b := by
    have hx := (hX xs (by simp)).2
    intro b
    simp only [hRdef, dX, blk_ish hx, hxs, typStar]
    cases f4 <;> fin_cases b <;> simp [basisCoord, Matrix.vecHead, Matrix.vecTail] <;> ring
  -- the absorber
  set W1 := mkW [b1] f1 ++ R1 with hW1d
  set W2 := mkW [b2] f2 ++ R2 with hW2d
  set W3 := mkW [b3] f3 ++ R3 with hW3d
  -- parities
  have par0 : basisCoord (-R) 0 ≡
      (((W1.map WE.cu ++ W2.map WE.cv ++ W3.map WE.cv).sum : ℕ) : ℤ) [ZMOD 2] := by
    unfold Int.ModEq
    rw [hd 0]
    simp only [hW1d, hW2d, hW3d, List.map_append, List.sum_append, blk_cu b1 hb1.2.2,
      blk_cv b2 hb2.2.2, blk_cv b3 hb3.2.2]
    push_cast
    cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> simp at p0 ⊢ <;> omega
  have par1 : basisCoord (-R) 1 ≡ (((W1.map WE.cv).sum : ℕ) : ℤ) [ZMOD 2] := by
    unfold Int.ModEq
    rw [hd 1]
    simp only [hW1d, List.map_append, List.sum_append, blk_cv b1 hb1.2.2]
    push_cast
    cases f1 <;> cases f4 <;> simp at p1 ⊢ <;> omega
  have par2 : basisCoord (-R) 2 ≡ (((W2.map WE.cu).sum : ℕ) : ℤ) [ZMOD 2] := by
    unfold Int.ModEq
    rw [hd 2]
    simp only [hW2d, List.map_append, List.sum_append, blk_cu b2 hb2.2.2]
    push_cast
    cases f2 <;> cases f4 <;> simp at p2 ⊢ <;> omega
  have par3 : basisCoord (-R) 3 ≡ (((W3.map WE.cu).sum : ℕ) : ℤ) [ZMOD 2] := by
    unfold Int.ModEq
    rw [hd 3]
    simp only [hW3d, List.map_append, List.sum_append, blk_cu b3 hb3.2.2]
    push_cast
    cases f3 <;> cases f4 <;> simp at p3 ⊢ <;> omega
  -- explicit coefficient lists
  have hr0cu : (mkW [r0] true).map WE.cu = [1] := by
    rw [mkW_blk_cu r0 hr0.2.2]; rfl
  have hr0cv : (mkW [r0] true).map WE.cv = [2] := by
    rw [mkW_blk_cv r0 hr0.2.2]; rfl
  have eW1u : W1.map WE.cu = [if f1 then 1 else 2] ++ ([1] ++ Q1.map sqQ) := by
    rw [hW1d, hR1, List.map_append, List.map_append, mkW_blk_cu b1 hb1.2.2, hr0cu,
      mkW_zip_cu_false hl1]
  have eW1v : W1.map WE.cv = [if f1 then 2 else 1] ++ ([2] ++ Q1.map sqP) := by
    rw [hW1d, hR1, List.map_append, List.map_append, mkW_blk_cv b1 hb1.2.2, hr0cv,
      mkW_zip_cv_false hl1]
  have eW2u : W2.map WE.cu = [if f2 then 1 else 2] ++ Q2.map sqP := by
    rw [hW2d, hR2, List.map_append, mkW_blk_cu b2 hb2.2.2, mkW_zip_cu_true hl2]
  have eW2v : W2.map WE.cv = [if f2 then 2 else 1] ++ Q2.map sqQ := by
    rw [hW2d, hR2, List.map_append, mkW_blk_cv b2 hb2.2.2, mkW_zip_cv_true hl2]
  have eW3u : W3.map WE.cu = [if f3 then 1 else 2] ++ Q3.map sqP := by
    rw [hW3d, hR3, List.map_append, mkW_blk_cu b3 hb3.2.2, mkW_zip_cu_true hl3]
  have eW3v : W3.map WE.cv = [if f3 then 2 else 1] ++ Q3.map sqQ := by
    rw [hW3d, hR3, List.map_append, mkW_blk_cv b3 hb3.2.2, mkW_zip_cv_true hl3]
  have hQ1 : ∀ q ∈ Q1, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 := fun q h => hQ q (by simp [h])
  have hQ2 : ∀ q ∈ Q2, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 := fun q h => hQ q (by simp [h])
  have hQ3 : ∀ q ∈ Q3, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 := fun q h => hQ q (by simp [h])
  have hbig' : (Q1.map sqP).countP (fun x => 10 < x) + (Q2.map sqP).countP (fun x => 10 < x) +
      (Q3.map sqP).countP (fun x => 10 < x) ≤ 1 := by
    simpa only [List.map_append, List.countP_append] using hbig
  -- direction 0 (e1)
  have sg0 : ∃ s : List Bool, s.length = (W1.map WE.cu ++ W2.map WE.cv ++ W3.map WE.cv).length ∧
      sgnSum s (W1.map WE.cu ++ W2.map WE.cv ++ W3.map WE.cv) = basisCoord (-R) 0 := by
    obtain ⟨C, D, hC, hC1, hD, hCD⟩ := hE1
    have hP : (W1.map WE.cu ++ W2.map WE.cv ++ W3.map WE.cv).Perm
        ((D ++ [if f1 then 1 else 2, if f2 then 2 else 1, if f3 then 2 else 1]) ++ C) := by
      rw [eW1u, eW2v, eW3v]
      refine List.perm_iff_count.2 (fun a => ?_)
      have := hCD.count_eq a
      simp only [List.map_append, List.count_append, List.count_cons, List.count_nil] at this ⊢
      omega
    refine signs_of_perm_complete hP (complete_append_of_le hC ?_) _ ?_ par0
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hD x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> split_ifs <;> omega
    · refine (ht 0).trans (hT0.trans ?_)
      rw [eW1u, eW2v, eW3v]
      simp only [List.map_append, List.sum_append, List.sum_cons, List.sum_nil]
      push_cast
      split_ifs <;> omega
  have sg1 : ∃ s : List Bool, s.length = (W1.map WE.cv).length ∧
      sgnSum s (W1.map WE.cv) = basisCoord (-R) 1 := by
    have hm : ∀ x ∈ W1.map WE.cv, 1 ≤ x ∧ x ≤ 20 := by
      rw [eW1v]
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
      rcases hx with rfl | rfl | ⟨q, hq, rfl⟩
      · split_ifs <;> omega
      · omega
      · exact (hQ1 q hq).2
    refine signs_small _ hm ?_ ?_ ?_ _ ?_ par1
    · rw [eW1v]; simp only [List.countP_append]; have h := hbig'; split_ifs <;> simp at h ⊢ <;> omega
    · rw [eW1v]; simp only [List.count_append]; omega
    · rw [eW1v]; simp; omega
    · refine (ht 1).trans (hT1.trans ?_)
      have := length_le_sum_of_pos (Q1.map sqP) (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact (hQ1 q hq).2.1)
      have hn : Q1.length + 3 ≤ (W1.map WE.cv).sum := by
        rw [eW1v]
        simp only [List.length_map, List.sum_append, List.sum_cons, List.sum_nil] at this ⊢
        split_ifs <;> omega
      exact_mod_cast hn
  have sg2 : ∃ s : List Bool, s.length = (W2.map WE.cu).length ∧
      sgnSum s (W2.map WE.cu) = basisCoord (-R) 2 := by
    have hm : ∀ x ∈ W2.map WE.cu, 1 ≤ x ∧ x ≤ 20 := by
      rw [eW2u]
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
      rcases hx with rfl | ⟨q, hq, rfl⟩
      · split_ifs <;> omega
      · exact (hQ2 q hq).2
    refine signs_small _ hm ?_ ?_ ?_ _ ?_ par2
    · rw [eW2u]; simp only [List.countP_append]; have h := hbig'; split_ifs <;> simp at h ⊢ <;> omega
    · rw [eW2u]; simp only [List.count_append]; omega
    · rw [eW2u]; simp; omega
    · refine (ht 2).trans (hT2.trans ?_)
      have := length_le_sum_of_pos (Q2.map sqP) (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact (hQ2 q hq).2.1)
      have hn : Q2.length + 1 ≤ (W2.map WE.cu).sum := by
        rw [eW2u]
        simp only [List.length_map, List.sum_append, List.sum_cons, List.sum_nil] at this ⊢
        split_ifs <;> omega
      exact_mod_cast hn
  have sg3 : ∃ s : List Bool, s.length = (W3.map WE.cu).length ∧
      sgnSum s (W3.map WE.cu) = basisCoord (-R) 3 := by
    have hm : ∀ x ∈ W3.map WE.cu, 1 ≤ x ∧ x ≤ 20 := by
      rw [eW3u]
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
      rcases hx with rfl | ⟨q, hq, rfl⟩
      · split_ifs <;> omega
      · exact (hQ3 q hq).2
    refine signs_small _ hm ?_ ?_ ?_ _ ?_ par3
    · rw [eW3u]; simp only [List.countP_append]; have h := hbig'; split_ifs <;> simp at h ⊢ <;> omega
    · rw [eW3u]; simp only [List.count_append]; omega
    · rw [eW3u]; simp; omega
    · refine (ht 3).trans (hT3.trans ?_)
      have := length_le_sum_of_pos (Q3.map sqP) (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact (hQ3 q hq).2.1)
      have hn : Q3.length + 1 ≤ (W3.map WE.cu).sum := by
        rw [eW3u]
        simp only [List.length_map, List.sum_append, List.sum_cons, List.sum_nil] at this ⊢
        split_ifs <;> omega
      exact_mod_cast hn
  -- types
  have ty1 : ∀ e ∈ W1, e.Ok ∧ e.HasType (basisVec 0) (basisVec 1) := by
    intro e he
    simp only [hW1d, hR1, List.mem_append] at he
    rcases he with h | h | h
    · exact mkW_ok (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨hb1.1, hb1.2.1, blk_normSq hb1.2.2⟩) _ e h
    · exact mkW_ok (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨hr0.1, hr0.2.1, blk_normSq hr0.2.2⟩) _ e h
    · exact mkW_zip_ok hG1 (fun q hq => (hQ1 q hq).1.normSq) _ e h
  have ty2 : ∀ e ∈ W2, e.Ok ∧ e.HasType (basisVec 2) (basisVec 0) := by
    intro e he
    simp only [hW2d, hR2, List.mem_append] at he
    rcases he with h | h
    · exact mkW_ok (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨hb2.1, hb2.2.1, blk_normSq hb2.2.2⟩) _ e h
    · exact mkW_zip_ok hG2 (fun q hq => (hQ2 q hq).1.normSq) _ e h
  have ty3 : ∀ e ∈ W3, e.Ok ∧ e.HasType (basisVec 3) (basisVec 0) := by
    intro e he
    simp only [hW3d, hR3, List.mem_append] at he
    rcases he with h | h
    · exact mkW_ok (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨hb3.1, hb3.2.1, blk_normSq hb3.2.2⟩) _ e h
    · exact mkW_zip_ok hG3 (fun q hq => (hQ3 q hq).1.normSq) _ e h
  obtain ⟨gsW, okW, sumW, permW⟩ := absorb W1 W2 W3 ty1 ty2 ty3 R sg0 sg1 sg2 sg3
  refine ⟨gsX ++ gsW, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    exacts [okX g hg, okW g hg]
  · rw [List.map_append, List.sum_append, sumX, hsumY, add_comm]; exact sumW
  · rw [List.flatMap_append, ← Multiset.coe_add, Multiset.coe_eq_coe.2 permX,
      Multiset.coe_eq_coe.2 permW]
    simp only [hY, hW1d, hW2d, hW3d, hR1, hR2, hR3, List.flatMap_append, mkW_flat,
      List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hp : pnums = fun a => gadNums a.1.1 a.1.2 ++ sqList a.2 := rfl
    have e1 := pmS_zip G1 Q1 hl1
    have e2 := pmS_zip G2 Q2 hl2
    have e3 := pmS_zip G3 Q3 hl3
    simp only [pmS, gmS, smS, hp, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ← Multiset.coe_add] at e1 e2 e3 ⊢
    refine Multiset.ext.2 fun a => ?_
    have c1 := congrArg (Multiset.count a) e1
    have c2 := congrArg (Multiset.count a) e2
    have c3 := congrArg (Multiset.count a) e3
    simp only [Multiset.count_add] at c1 c2 c3 ⊢
    omega

/-! ## Splitting the gadgets (Lemma 8: key pairing of the non-AB gadgets, star pair) -/

theorem countP_zero_of_perm {α : Type*} {l l1 l2 : List α} (p : α → Bool) (h : l.Perm (l1 ++ l2))
    (h1 : l.countP p ≤ l1.countP p) : l2.countP p = 0 := by
  have := h.countP_eq p; rw [List.countP_append] at this; omega

theorem gad_split (gads : List (Tile × ℕ)) (hg : ∀ g ∈ gads, GOk g ∧ g.1.typ ∈ tyAll)
    (hst : 2 ≤ cntTy gads typStar) :
    ∃ (G1 G2 G3 Gl : List (Tile × ℕ)) (GP1 : List ((Tile × ℕ) × (Tile × ℕ))) (s1 s2 : Tile × ℕ),
      gmS gads = gmS G1 + gmS G2 + gmS G3 + gmS (flatP GP1) + gmS Gl + gmS [s1, s2] ∧
      gads.length = G1.length + G2.length + G3.length + 2 * GP1.length + Gl.length + 2 ∧
      G1.length = cntTy gads typAB1 ∧ G2.length = cntTy gads typAB2 ∧
      G3.length = cntTy gads typAB3 ∧
      (∀ g ∈ G1, GOk g ∧ g.1.typ = typAB1) ∧ (∀ g ∈ G2, GOk g ∧ g.1.typ = typAB2) ∧
      (∀ g ∈ G3, GOk g ∧ g.1.typ = typAB3) ∧
      (∀ p ∈ GP1, GOk p.1 ∧ GOk p.2 ∧ p.1.1.typ = p.2.1.typ) ∧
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
  refine ⟨G1, G2, G3, Gl, GP1, sp.1, sp.2, ?_, ?_, hl1, hl2, hl3, ?_, ?_, ?_, ?_, hGnd, ?_,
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
  · intro g h
    have m := hGLmem g h
    exact ⟨(hg g (mGn g m)).1, (hg g (mGn g m)).2, nGn g m⟩

/-! ## Lemma Z of M3 -/

theorem lemmaZ_m3 (hTS : TargetSpec) : ZSpec := by
  sorry

end M3I
end PowerProducts

#print axioms PowerProducts.M3I.lemmaZ_m3
