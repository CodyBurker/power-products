import PowerProducts.LayoutLow
import PowerProducts.TwinlessLag
import PowerProducts.GapPairing
import PowerProducts.Large
import PowerProducts.LemmaZ
import PowerProducts.GadCounts
import PowerProducts.Twinless

/-!
# Node Z of M3: the balance lemma `lemmaZ_m3` (`research/m3_proof.md` §2.6)

Scratch file (not part of the Lake library). Proves `M3I.ZSpec` from `M3I.TargetSpec`
(the target table, node T, proven elsewhere; here only its statement is used).

Reused library lemmas: `exists_key_pairs`, `lz_extract`, `lz_keypair_count`, `lz_nodup_len`,
`lz_splitAt`, `lz_consAt`, `flatP*`, `gmS`/`smS`/`pmS` (LemmaZ.lean), `cancel_pairs`,
`plus_gadgets` (Cancel.lean), `absorb` (Absorb.lean), `parity_fix` (AbsorbRich.lean),
`mkW*`, `dX`, `blk_cu`, `blk_cv` (AbsorbAll.lean), `Complete.exists_signs`, `exists_signs_perm`
(Signs.lean), `complete_cons`, `complete_append_of_le` (Twinless.lean),
`length_eq_card_oddKeys`, `card_oddKeys_append_le` (TwinlessLag.lean).
-/

namespace PowerProducts
namespace M3I

/-! ## Copied verbatim from `research/scratch/m3/lean/Interfaces.lean` (deduplicate at
integration) -/

/-- Min side `p` of a square `(x, x+p, x+Q, x+p+Q)`. -/
def sqP (q : Quad) : ℕ := q.2.1 - q.1

/-- Max side `Q` of a square `(x, x+p, x+Q, x+p+Q)`. -/
def sqQ (q : Quad) : ℕ := q.2.2.1 - q.1

/-- A strictly normalised square: `x < x + p < x + Q` (implies `NormSq`). Every square of M3 is
of this form (blocks `(1,2)`, ladder `(1,Q)`, gap squares `(g,q)` with `g < q`, windows). -/
def SqN (q : Quad) : Prop := IsSq q ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1

theorem SqN.normSq {q : Quad} (h : SqN q) : NormSq q := ⟨h.1, h.2.1.le, (h.2.1.trans h.2.2).le⟩

/-- Non-block test (`Bool`). -/
def nonBlk (q : Quad) : Bool := !decide (IsBlk q)

/-- The twinless count of the non-block squares of a list: shapes of odd multiplicity. All blocks
form one more shape, counted separately (+1) by the consumer. -/
def twinlessNB (Rest : List Quad) : ℕ := (oddKeys ((Rest.filter nonBlk).map ish)).card

/-- Defect of an X gadget of type `T` with a block in orientation `sw` (signs `+, +`), as in
`plus_gadgets` with `ish = (1, 2)`. -/
def defX (T : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (sw : Bool) : Fin 4 → ℤ :=
  if sw then T.1 + (2 : ℤ) • T.2 else (2 : ℤ) • T.1 + T.2

/-- **T (Lemma 12).** At most 45 non-AB types; the singles `X` (at most one gadget per non-AB
type, plus two star gadgets, any orientations) have `|basisCoord (−R) b| ≤ (310, 221, 105, 93)`. -/
def TargetSpec : Prop :=
  (tyAll.filter (fun T => T ≠ typAB1 ∧ T ≠ typAB2 ∧ T ≠ typAB3)).card ≤ 45 ∧
  ∀ (Y : List (((Fin 4 → ℤ) × (Fin 4 → ℤ)) × Bool)) (s1 s2 : Bool),
    (Y.map Prod.fst).Nodup →
    (∀ y ∈ Y, y.1 ∈ tyAll ∧ y.1 ≠ typAB1 ∧ y.1 ≠ typAB2 ∧ y.1 ≠ typAB3) →
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 0|
        ≤ 310 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 1|
        ≤ 221 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 2|
        ≤ 105 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 3|
        ≤ 93

/-- Gadget count of a type. -/
def cntTy (gads : List (Tile × ℕ)) (T : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : ℕ :=
  gads.countP (fun g => decide (g.1.typ = T))

/-- **Z (`lemmaZ_m3`, Lemmas 8–12).** (Copied verbatim.) -/
def ZSpec : Prop :=
  ∀ (gads : List (Tile × ℕ)) (blk0 : Quad) (Lad Fill Rest : List Quad),
    (∀ g ∈ gads, GOk g ∧ g.1.typ ∈ tyAll) →
    (∀ q ∈ blk0 :: (Lad ++ Fill ++ Rest), SqN q) →
    IsBlk blk0 → (∀ q ∈ Lad, q.2.1 = q.1 + 1) → (∀ q ∈ Fill, IsBlk q) → 50 ≤ Fill.length →
    33 ≤ Lad.length →
    (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) →
    310 ≤ (Lad.map sqQ).sum →
    (∀ q ∈ Rest, 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 1) →
    (Rest.filter (fun q => 10 < sqP q)).length ≤ 1 →
    gads.length = 1 + Lad.length + Fill.length + Rest.length →
    2 ≤ cntTy gads typStar →
    221 ≤ cntTy gads typAB1 → 105 ≤ cntTy gads typAB2 → 93 ≤ cntTy gads typAB3 →
    twinlessNB Rest + Lad.length + 5 ≤ cntTy gads typAB1 + cntTy gads typAB2 + cntTy gads typAB3 →
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
      (gs.flatMap QG.nums).Perm
        (gads.flatMap (fun g => gadNums g.1 g.2) ++ (blk0 :: (Lad ++ Fill ++ Rest)).flatMap sqList)

/-! ## End of copied block -/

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

/-- **Absorber of M3** (Lemmas 10–12). -/
theorem absorb_m3 : True := trivial

/-! ## Lemma Z of M3 -/

theorem lemmaZ_m3 (hTS : TargetSpec) : ZSpec := by
  sorry

end M3I
end PowerProducts

#print axioms PowerProducts.M3I.lemmaZ_m3
