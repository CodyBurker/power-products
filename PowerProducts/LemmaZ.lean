import PowerProducts.AbsorbAll
import PowerProducts.Pairing

/-!
# Lemma Z (M1, `research/asymptotic_proof.md` §4)

`lemmaZ`: gadgets and squares with enough blocks, 210-squares, AB gadgets and a star pair can be
matched and oriented with total defect `0`. Gadgets and squares are paired by key
(`exists_key_pairs`); a star pair gives the odd-weight single; absorber pairs of the three AB types
take all remaining unpaired squares (`lz_absorb`, built on `absorb_all`); the rest cancels exactly
(`cancel_pairs`).
-/

namespace PowerProducts

open scoped List

/-! ## Generic list helpers -/

theorem lz_extract {α : Type*} (l : List α) (p : α → Bool) (c : ℕ) (h : c ≤ l.countP p) :
    ∃ l1 l2, l.Perm (l1 ++ l2) ∧ l1.length = c ∧ (∀ x ∈ l1, p x) ∧
      ∀ q : α → Bool, (∀ x, p x → q x = false) → l2.countP q = l.countP q := by
  refine ⟨(l.filter p).take c, (l.filter p).drop c ++ l.filter (fun x => !p x), ?_, ?_, ?_, ?_⟩
  · rw [← List.append_assoc, List.take_append_drop]
    exact (List.filter_append_perm p l).symm
  · rw [List.length_take, ← List.countP_eq_length_filter]; omega
  · intro x hx
    exact (List.mem_filter.1 (List.mem_of_mem_take hx)).2
  · intro q hq
    have hp : l.Perm ((l.filter p).take c ++ ((l.filter p).drop c ++ l.filter (fun x => !p x))) := by
      rw [← List.append_assoc, List.take_append_drop]
      exact (List.filter_append_perm p l).symm
    rw [hp.countP_eq]
    simp only [List.countP_append]
    have : ((l.filter p).take c).countP q = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      have := (List.mem_filter.1 (List.mem_of_mem_take hx)).2
      simp [hq x this]
    omega

theorem lz_countP_flat {α : Type*} (q : α → Bool) (P : List (α × α)) (hP : ∀ p ∈ P, q p.1 = q p.2) :
    (P.flatMap (fun p => [p.1, p.2])).countP q = 2 * P.countP (fun p => q p.1) := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons]
    rw [ih (fun x hx => hP x (by simp [hx]))]
    have := hP p (by simp)
    simp only [List.countP_nil, this]
    split_ifs <;> omega

theorem lz_keypair_count {α β : Type*} [DecidableEq β] (f : α → β) (l : List α)
    (P : List (α × α)) (L : List α)
    (hperm : l.Perm (P.flatMap (fun p => [p.1, p.2]) ++ L)) (hkey : ∀ p ∈ P, f p.1 = f p.2)
    (hnd : (L.map f).Nodup) (k : β) :
    l.countP (fun x => decide (f x = k)) ≤ 2 * P.countP (fun p => decide (f p.1 = k)) + 1 := by
  rw [hperm.countP_eq, List.countP_append,
    lz_countP_flat _ P (fun p hp => by simp [hkey p hp])]
  have : L.countP (fun x => decide (f x = k)) ≤ 1 := by
    have h1 := List.nodup_iff_count_le_one.1 hnd k
    rw [List.count, List.countP_map] at h1
    convert h1 using 2
    funext x
    by_cases hx : f x = k
    · simp [hx]
    · simp [hx]
  omega

theorem lz_nodup_len {α β : Type*} [DecidableEq β] (f : α → β) (L : List α) (S : Finset β)
    (hnd : (L.map f).Nodup) (hS : ∀ x ∈ L, f x ∈ S) : L.length ≤ S.card := by
  have h1 := List.toFinset_card_of_nodup hnd
  rw [List.length_map] at h1
  rw [← h1]
  apply Finset.card_le_card
  intro y hy
  simp only [List.mem_toFinset, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hS x hx


/-- Flatten a list of pairs. -/
def flatP {α : Type*} (P : List (α × α)) : List α := P.flatMap (fun p => [p.1, p.2])

theorem flatP_len {α : Type*} (P : List (α × α)) : (flatP P).length = 2 * P.length := by
  induction P with
  | nil => simp [flatP]
  | cons p P ih => simp only [flatP, List.flatMap_cons, List.length_append] at ih ⊢; simp; omega

theorem flatP_prop {α : Type*} {Q : α → Prop} {P : List (α × α)} (h : ∀ p ∈ P, Q p.1 ∧ Q p.2) :
    ∀ x ∈ flatP P, Q x := by
  intro x hx
  simp only [flatP, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨p, hp, rfl | rfl⟩ := hx
  exacts [(h p hp).1, (h p hp).2]

theorem flatP_perm {α : Type*} {P P' : List (α × α)} (h : P.Perm P') : (flatP P).Perm (flatP P') :=
  h.flatMap_right _

theorem flatP_append {α : Type*} (P P' : List (α × α)) : flatP (P ++ P') = flatP P ++ flatP P' := by
  simp [flatP]

theorem flatP_single {α : Type*} (p : α × α) : flatP [p] = [p.1, p.2] := by simp [flatP]

theorem mem_of_perm_flat {α : Type*} {l L : List α} {P : List (α × α)}
    (h : l.Perm (flatP P ++ L)) : (∀ p ∈ P, p.1 ∈ l ∧ p.2 ∈ l) ∧ ∀ x ∈ L, x ∈ l := by
  constructor
  · intro p hp
    constructor <;>
    · refine h.symm.subset (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, ?_⟩))
      simp
  · intro x hx; exact h.symm.subset (List.mem_append_right _ hx)

/-! ## Multisets of numbers -/

def gmS (G : List (Tile × ℕ)) : Multiset ℕ := ((G.flatMap (fun g => gadNums g.1 g.2) : List ℕ) : Multiset ℕ)
def smS (S : List Quad) : Multiset ℕ := ((S.flatMap sqList : List ℕ) : Multiset ℕ)
def pmS (Z : List GS) : Multiset ℕ := ((Z.flatMap pnums : List ℕ) : Multiset ℕ)

@[simp] theorem gmS_nil : gmS [] = 0 := rfl
@[simp] theorem smS_nil : smS [] = 0 := rfl
@[simp] theorem pmS_nil : pmS [] = 0 := rfl
@[simp] theorem gmS_append (G G' : List (Tile × ℕ)) : gmS (G ++ G') = gmS G + gmS G' := by
  simp [gmS, List.flatMap_append]
@[simp] theorem smS_append (G G' : List Quad) : smS (G ++ G') = smS G + smS G' := by
  simp [smS, List.flatMap_append]
@[simp] theorem pmS_append (G G' : List GS) : pmS (G ++ G') = pmS G + pmS G' := by
  simp [pmS, List.flatMap_append]
@[simp] theorem gmS_cons (g : Tile × ℕ) (G : List (Tile × ℕ)) :
    gmS (g :: G) = (gadNums g.1 g.2 : Multiset ℕ) + gmS G := by
  simp [gmS, List.flatMap_cons]
@[simp] theorem smS_cons (g : Quad) (G : List Quad) :
    smS (g :: G) = (sqList g : Multiset ℕ) + smS G := by
  simp [smS, List.flatMap_cons]
@[simp] theorem pmS_cons (g : GS) (G : List GS) :
    pmS (g :: G) = (gadNums g.1.1 g.1.2 : Multiset ℕ) + (sqList g.2 : Multiset ℕ) + pmS G := by
  simp [pmS, List.flatMap_cons, pnums]

theorem gmS_perm {G G' : List (Tile × ℕ)} (h : G.Perm G') : gmS G = gmS G' :=
  Multiset.coe_eq_coe.2 (h.flatMap_right _)
theorem smS_perm {G G' : List Quad} (h : G.Perm G') : smS G = smS G' :=
  Multiset.coe_eq_coe.2 (h.flatMap_right _)

theorem pmS_zip : ∀ (G : List (Tile × ℕ)) (S : List Quad), G.length = S.length →
    pmS (G.zip S) = gmS G + smS S
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | g :: G, s :: S, h => by
    simp only [List.zip_cons_cons, pmS_cons, gmS_cons, smS_cons]
    rw [pmS_zip G S (by simpa using h)]
    abel

theorem gm_pairs (P : List ((Tile × ℕ) × (Tile × ℕ))) :
    ((P.flatMap (fun p => gadNums p.1.1 p.1.2 ++ gadNums p.2.1 p.2.2) : List ℕ) : Multiset ℕ) =
      gmS (flatP P) := by
  unfold gmS flatP; congr 1
  induction P with
  | nil => rfl
  | cons p P ih => simp [List.flatMap_cons, ih]

theorem sm_pairs (P : List (Quad × Quad)) :
    ((P.flatMap (fun p => sqList p.1 ++ sqList p.2) : List ℕ) : Multiset ℕ) = smS (flatP P) := by
  unfold smS flatP; congr 1
  induction P with
  | nil => rfl
  | cons p P ih => simp [List.flatMap_cons, ih]

theorem lz_zip_prop {G : List (Tile × ℕ)} {S : List Quad} {PG : (Tile × ℕ) → Prop}
    {PS : Quad → Prop} (hG : ∀ g ∈ G, PG g) (hS : ∀ s ∈ S, PS s) :
    ∀ p ∈ G.zip S, PG p.1 ∧ PS p.2 := by
  rintro ⟨a, b⟩ hp
  have := List.of_mem_zip hp
  exact ⟨hG a this.1, hS b this.2⟩

/-! ## Specific facts -/

instance : DecidablePred IsBlk := fun q => by unfold IsBlk IsSq; infer_instance

theorem isBlk_of_ish {q : Quad} (hq : IsSq q) (h : ish q = (1, 2)) : IsBlk q := by
  simp only [ish, Prod.mk.injEq] at h
  exact ⟨hq, by omega, by omega⟩

theorem typ_ne : typAB1 ≠ typAB2 ∧ typAB1 ≠ typAB3 ∧ typAB2 ≠ typAB3 ∧ typStar ≠ typAB1 ∧
    typStar ≠ typAB2 ∧ typStar ≠ typAB3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrFun (congrArg Prod.fst h) 0 <;>
    simp [typAB1, typAB2, typAB3, typStar, basisVec] at this


theorem lz_splitAt {α : Type*} (l : List α) (a : ℕ) (h : a ≤ l.length) :
    ∃ l1 l2, l = l1 ++ l2 ∧ l1.length = a ∧ l.length = a + l2.length :=
  ⟨l.take a, l.drop a, (List.take_append_drop a l).symm, by simp; omega, by simp; omega⟩

theorem lz_consAt {α : Type*} (l : List α) (h : 0 < l.length) :
    ∃ x l', l = x :: l' ∧ l.length = l'.length + 1 := by
  cases l with
  | nil => simp at h
  | cons x l' => exact ⟨x, l', rfl, rfl⟩

/-- Squares with entries bounded by `N`. -/
def SQ (N : ℕ) (q : Quad) : Prop := NormSq q ∧ q.2.1 ≤ N ∧ q.2.2.1 ≤ N

/-- **The absorber step**, in list form: singles `x1 :: x2 :: Gl`, absorber gadget lists of the
three AB types, and squares: blocks `Bl`, 210-squares `H`, and any others `R`. -/
theorem lz_absorb (N K M : ℕ) (x1 x2 : Tile × ℕ) (Gl G1 G2 G3 : List (Tile × ℕ))
    (Bl H R : List Quad)
    (hX : ∀ g ∈ x1 :: x2 :: Gl, GOk g ∧ ∀ i, |g.1.typ.1 i| ≤ M ∧ |g.1.typ.2 i| ≤ M)
    (hx1 : x1.1.typ = typStar)
    (hG1 : ∀ g ∈ G1, GOk g ∧ g.1.typ = typAB1) (hG2 : ∀ g ∈ G2, GOk g ∧ g.1.typ = typAB2)
    (hG3 : ∀ g ∈ G3, GOk g ∧ g.1.typ = typAB3)
    (hB : ∀ q ∈ Bl, IsBlk q ∧ SQ N q) (hH : ∀ q ∈ H, q.2.1 = q.1 + 210 ∧ SQ N q)
    (hR : ∀ q ∈ R, SQ N q)
    (hHl : H.length = 4 * K) (hBl : Gl.length + 845 ≤ Bl.length)
    (hl1 : 421 + 2 * K ≤ G1.length) (hl2 : 211 + K ≤ G2.length) (hl3 : 211 + K ≤ G3.length)
    (hsum : G1.length + G2.length + G3.length + Gl.length + 2 = Bl.length + H.length + R.length)
    (hK : N ≤ 210 * K) (hM : 12 * M * (Gl.length + 2) ≤ 210 * K) :
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
      ((gs.flatMap QG.nums : List ℕ) : Multiset ℕ) =
        gmS (x1 :: x2 :: Gl) + gmS G1 + gmS G2 + gmS G3 + smS Bl + smS H + smS R := by
  have blB : ∀ q ∈ Bl, IsBlk q := fun q h => (hB q h).1
  have sqB : ∀ q ∈ Bl, SQ N q := fun q h => (hB q h).2
  have tH : ∀ q ∈ H, q.2.1 = q.1 + 210 := fun q h => (hH q h).1
  have sqH : ∀ q ∈ H, SQ N q := fun q h => (hH q h).2
  clear hB hH
  -- splitting the blocks
  obtain ⟨bx, Bs', rfl, lB0⟩ := lz_consAt Bl (by omega)
  obtain ⟨Bs, Bt, rfl, lB1, lB2⟩ := lz_splitAt Bs' (Gl.length + 1) (by omega)
  obtain ⟨bb1, Bt1, rfl, lB3⟩ := lz_consAt Bt (by omega)
  obtain ⟨bb2, Bt2, rfl, lB4⟩ := lz_consAt Bt1 (by omega)
  obtain ⟨bb3, Bt3, rfl, lB5⟩ := lz_consAt Bt2 (by omega)
  obtain ⟨BA1, Bt4, rfl, lB6, lB7⟩ := lz_splitAt Bt3 210 (by omega)
  obtain ⟨BB1, Bt5, rfl, lB8, lB9⟩ := lz_splitAt Bt4 210 (by omega)
  obtain ⟨BA2, Bt6, rfl, lB10, lB11⟩ := lz_splitAt Bt5 210 (by omega)
  obtain ⟨BA3, Brest, rfl, lB12, lB13⟩ := lz_splitAt Bt6 210 (by omega)
  -- splitting the 210-squares
  obtain ⟨H1, T1, rfl, lH1, lH2⟩ := lz_splitAt H K (by omega)
  obtain ⟨H1', T2, rfl, lH3, lH4⟩ := lz_splitAt T1 K (by omega)
  obtain ⟨H2, H3, rfl, lH5, lH6⟩ := lz_splitAt T2 K (by omega)
  -- the other squares
  obtain ⟨O, hOd⟩ : ∃ O, O = Brest ++ R := ⟨_, rfl⟩
  have sqO : ∀ q ∈ O, SQ N q := by
    intro q h
    rw [hOd, List.mem_append] at h
    rcases h with h | h
    · exact sqB q (by simp [h])
    · exact hR q h
  have hOl : O.length = Brest.length + R.length := by rw [hOd, List.length_append]
  obtain ⟨o1, ho1⟩ := Nat.exists_eq_add_of_le hl1
  obtain ⟨o2, ho2⟩ := Nat.exists_eq_add_of_le hl2
  obtain ⟨o3, ho3⟩ := Nat.exists_eq_add_of_le hl3
  obtain ⟨O1, U, rfl, lO1, lO2⟩ := lz_splitAt O o1 (by simp only [List.length_append, List.length_cons] at *; omega)
  obtain ⟨O2, O3, rfl, lO3, lO4⟩ := lz_splitAt U o2 (by simp only [List.length_append, List.length_cons] at *; omega)
  -- splitting the absorber gadgets
  obtain ⟨g1, G1', rfl, lg1⟩ := lz_consAt G1 (by omega)
  obtain ⟨Ga1, V1, rfl, lg2, lg3⟩ := lz_splitAt G1' 210 (by omega)
  obtain ⟨Gb1, V2, rfl, lg4, lg5⟩ := lz_splitAt V1 210 (by omega)
  obtain ⟨Gh1, V3, rfl, lg6, lg7⟩ := lz_splitAt V2 K (by omega)
  obtain ⟨Gh1', Go1, rfl, lg8, lg9⟩ := lz_splitAt V3 K (by omega)
  obtain ⟨g2, G2', rfl, lg10⟩ := lz_consAt G2 (by omega)
  obtain ⟨Ga2, V4, rfl, lg11, lg12⟩ := lz_splitAt G2' 210 (by omega)
  obtain ⟨Gh2, Go2, rfl, lg13, lg14⟩ := lz_splitAt V4 K (by omega)
  obtain ⟨g3, G3', rfl, lg15⟩ := lz_consAt G3 (by omega)
  obtain ⟨Ga3, V5, rfl, lg16, lg17⟩ := lz_splitAt G3' 210 (by omega)
  obtain ⟨Gh3, Go3, rfl, lg18, lg19⟩ := lz_splitAt V5 K (by omega)
  simp only [List.length_append, List.length_cons] at *
  -- the singles
  have hXs : ∀ p ∈ (x1, bx) :: (x2 :: Gl).zip Bs, GOk p.1 ∧ IsBlk p.2 ∧
      ∀ i, |p.1.1.typ.1 i| ≤ M ∧ |p.1.1.typ.2 i| ≤ M := by
    intro p hp
    have : p.1 ∈ x1 :: x2 :: Gl ∧ IsBlk p.2 := by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨by simp, blB _ (by simp)⟩
      · exact lz_zip_prop (PG := fun g => g ∈ x1 :: x2 :: Gl) (PS := IsBlk)
          (fun g hg' => List.mem_cons_of_mem _ hg') (fun q hq' => blB q (by simp [hq'])) p hp
    exact ⟨(hX _ this.1).1, this.2, (hX _ this.1).2⟩
  have hW1 : ∀ p ∈ (g1, bb1) :: (Ga1.zip BA1 ++ Gb1.zip BB1 ++ Gh1.zip H1 ++ Gh1'.zip H1' ++
      Go1.zip O1), GOk p.1 ∧ p.1.1.typ = typAB1 ∧ NormSq p.2 ∧ p.2.2.1 ≤ N ∧ p.2.2.2.1 ≤ N := by
    intro p hp
    have : (GOk p.1 ∧ p.1.1.typ = typAB1) ∧ SQ N p.2 := by
      simp only [List.mem_cons, List.mem_append, or_assoc] at hp
      rcases hp with rfl | hp | hp | hp | hp | hp
      · exact ⟨hG1 _ (by simp), sqB _ (by simp)⟩
      all_goals
        refine lz_zip_prop (PG := fun g => GOk g ∧ g.1.typ = typAB1) (PS := SQ N) ?_ ?_ p hp
        · intro g hg'; exact hG1 g (by simp [hg'])
        · intro q hq'
          first | (apply sqB; simp [hq']; done) | (apply sqH; simp [hq']; done) | (apply sqO; simp [hq'])
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hW2 : ∀ p ∈ (g2, bb2) :: (Ga2.zip BA2 ++ Gh2.zip H2 ++ Go2.zip O2),
      GOk p.1 ∧ p.1.1.typ = typAB2 ∧ NormSq p.2 ∧ p.2.2.1 ≤ N ∧ p.2.2.2.1 ≤ N := by
    intro p hp
    have : (GOk p.1 ∧ p.1.1.typ = typAB2) ∧ SQ N p.2 := by
      simp only [List.mem_cons, List.mem_append, or_assoc] at hp
      rcases hp with rfl | hp | hp | hp
      · exact ⟨hG2 _ (by simp), sqB _ (by simp)⟩
      all_goals
        refine lz_zip_prop (PG := fun g => GOk g ∧ g.1.typ = typAB2) (PS := SQ N) ?_ ?_ p hp
        · intro g hg'; exact hG2 g (by simp [hg'])
        · intro q hq'
          first | (apply sqB; simp [hq']; done) | (apply sqH; simp [hq']; done) | (apply sqO; simp [hq'])
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hW3 : ∀ p ∈ (g3, bb3) :: (Ga3.zip BA3 ++ Gh3.zip H3 ++ Go3.zip O3),
      GOk p.1 ∧ p.1.1.typ = typAB3 ∧ NormSq p.2 ∧ p.2.2.1 ≤ N ∧ p.2.2.2.1 ≤ N := by
    intro p hp
    have : (GOk p.1 ∧ p.1.1.typ = typAB3) ∧ SQ N p.2 := by
      simp only [List.mem_cons, List.mem_append, or_assoc] at hp
      rcases hp with rfl | hp | hp | hp
      · exact ⟨hG3 _ (by simp), sqB _ (by simp)⟩
      all_goals
        refine lz_zip_prop (PG := fun g => GOk g ∧ g.1.typ = typAB3) (PS := SQ N) ?_ ?_ p hp
        · intro g hg'; exact hG3 g (by simp [hg'])
        · intro q hq'
          first | (apply sqB; simp [hq']; done) | (apply sqH; simp [hq']; done) | (apply sqO; simp [hq'])
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hA : ∀ p ∈ Ga1.zip BA1 ++ Gb1.zip BB1 ++ Ga2.zip BA2 ++ Ga3.zip BA3, IsBlk p.2 := by
    intro p hp
    simp only [List.mem_append, or_assoc] at hp
    rcases hp with hp | hp | hp | hp <;>
      exact (lz_zip_prop (PG := fun _ => True) (PS := IsBlk) (fun _ _ => trivial)
        (by intro q hq'; exact blB q (by simp [hq'])) p hp).2
  have hHH : ∀ p ∈ Gh1.zip H1 ++ Gh1'.zip H1' ++ Gh2.zip H2 ++ Gh3.zip H3,
      p.2.2.1 = p.2.1 + 210 := by
    intro p hp
    simp only [List.mem_append, or_assoc] at hp
    rcases hp with hp | hp | hp | hp <;>
      exact (lz_zip_prop (PG := fun _ => True) (PS := fun q => q.2.1 = q.1 + 210)
        (fun _ _ => trivial) (by intro q hq'; exact tH q (by simp [hq'])) p hp).2
  have hXl : ((x2 :: Gl).zip Bs).length = Gl.length + 1 := by simp; omega
  have hMX : 12 * M * (((x2 :: Gl).zip Bs).length + 1) ≤ 210 * K := by rw [hXl]; exact hM
  obtain ⟨gsA, okA, sumA, permA⟩ := absorb_all N K M ((x2 :: Gl).zip Bs) (x1, bx)
    (g1, bb1) (g2, bb2) (g3, bb3) (Ga1.zip BA1) (Gb1.zip BB1) (Gh1.zip H1) (Gh1'.zip H1')
    (Go1.zip O1) (Ga2.zip BA2) (Gh2.zip H2) (Go2.zip O2) (Ga3.zip BA3) (Gh3.zip H3) (Go3.zip O3)
    hXs hx1 hW1 hW2 hW3 (blB _ (by simp)) (blB _ (by simp)) (blB _ (by simp)) hA hHH
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) hK hMX
  refine ⟨gsA, okA, sumA, ?_⟩
  rw [Multiset.coe_eq_coe.2 permA, ← List.flatMap_append, ← List.flatMap_append,
    ← List.flatMap_append]
  change pmS _ = _
  have z0 : (x2 :: Gl).length = Bs.length := by simp; omega
  have z1 : Ga1.length = BA1.length := by omega
  have z2 : Gb1.length = BB1.length := by omega
  have z3 : Gh1.length = H1.length := by omega
  have z4 : Gh1'.length = H1'.length := by omega
  have z5 : Go1.length = O1.length := by omega
  have z6 : Ga2.length = BA2.length := by omega
  have z7 : Gh2.length = H2.length := by omega
  have z8 : Go2.length = O2.length := by omega
  have z9 : Ga3.length = BA3.length := by omega
  have z10 : Gh3.length = H3.length := by omega
  have z11 : Go3.length = O3.length := by omega
  simp only [pmS_append, pmS_cons, pmS_zip _ _ z0, pmS_zip _ _ z1, pmS_zip _ _ z2, pmS_zip _ _ z3,
    pmS_zip _ _ z4, pmS_zip _ _ z5, pmS_zip _ _ z6, pmS_zip _ _ z7, pmS_zip _ _ z8,
    pmS_zip _ _ z9, pmS_zip _ _ z10, pmS_zip _ _ z11, gmS_append, gmS_cons, smS_append, smS_cons]
  have eO := congrArg smS hOd
  simp only [smS_append] at eO
  refine Multiset.ext.2 fun a => ?_
  have := congrArg (Multiset.count a) eO
  simp only [Multiset.count_add] at this ⊢
  omega
/-! ## Lemma Z -/

theorem lemmaZ (N K M : ℕ) (gads : List (Tile × ℕ)) (Qreg Qirr : List Quad)
    (Ty : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ))) (Sh : Finset (ℤ × ℤ))
    (hg : ∀ g ∈ gads, GOk g ∧ g.1.typ ∈ Ty ∧ ∀ i, |g.1.typ.1 i| ≤ M ∧ |g.1.typ.2 i| ≤ M)
    (hq : ∀ q ∈ Qreg ++ Qirr, NormSq q ∧ q.2.1 ≤ N ∧ q.2.2.1 ≤ N)
    (hsh : ∀ q ∈ Qreg, ish q ∈ Sh)
    (hlen : gads.length = Qreg.length + Qirr.length)
    (hblk : Ty.card + 900 ≤ Qreg.countP (fun q => decide (IsBlk q)))
    (h210 : 4 * K ≤ Qirr.countP (fun q => q.2.1 = q.1 + 210))
    (hK : N ≤ 210 * K) (hM : 12 * M * (Ty.card + 2) ≤ 210 * K)
    (hstar : 2 ≤ gads.countP (fun g => decide (g.1.typ = typStar)))
    (hc1 : 2 * K + 440 ≤ gads.countP (fun g => decide (g.1.typ = typAB1)))
    (hc2 : K + 230 ≤ gads.countP (fun g => decide (g.1.typ = typAB2)))
    (hc3 : K + 230 ≤ gads.countP (fun g => decide (g.1.typ = typAB3)))
    (hZ3 : Qirr.length + Sh.card + Ty.card + 1000 ≤
      gads.countP (fun g => decide (g.1.typ = typAB1)) +
      gads.countP (fun g => decide (g.1.typ = typAB2)) +
      gads.countP (fun g => decide (g.1.typ = typAB3))) :
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
      (gs.flatMap QG.nums).Perm
        (gads.flatMap (fun g => gadNums g.1 g.2) ++ (Qreg ++ Qirr).flatMap sqList) := by
  -- pairing by key
  obtain ⟨GP, Gl, hGperm, hGkey, hGnd⟩ := exists_key_pairs (fun g : Tile × ℕ => g.1.typ) gads
  change gads.Perm (flatP GP ++ Gl) at hGperm
  obtain ⟨QP, QL, hQperm, hQkey, hQnd⟩ := exists_key_pairs ish Qreg
  change Qreg.Perm (flatP QP ++ QL) at hQperm
  obtain ⟨hGPmem, hGLmem⟩ := mem_of_perm_flat hGperm
  obtain ⟨hQPmem, hQLmem⟩ := mem_of_perm_flat hQperm
  have hGLlen : Gl.length ≤ Ty.card :=
    lz_nodup_len (fun g : Tile × ℕ => g.1.typ) Gl Ty hGnd (fun g hgl => (hg g (hGLmem g hgl)).2.1)
  have hQLlen : QL.length ≤ Sh.card :=
    lz_nodup_len ish QL Sh hQnd (fun q hql => hsh q (hQLmem q hql))
  have hGlen : gads.length = 2 * GP.length + Gl.length := by
    rw [hGperm.length_eq, List.length_append, flatP_len]
  have hQlen : Qreg.length = 2 * QP.length + QL.length := by
    rw [hQperm.length_eq, List.length_append, flatP_len]
  -- counts
  have cS : gads.countP (fun g => decide (g.1.typ = typStar)) ≤
      2 * GP.countP (fun p => decide (p.1.1.typ = typStar)) + 1 :=
    lz_keypair_count (fun g : Tile × ℕ => g.1.typ) gads GP Gl hGperm hGkey hGnd typStar
  have c1 : gads.countP (fun g => decide (g.1.typ = typAB1)) ≤
      2 * GP.countP (fun p => decide (p.1.1.typ = typAB1)) + 1 :=
    lz_keypair_count (fun g : Tile × ℕ => g.1.typ) gads GP Gl hGperm hGkey hGnd typAB1
  have c2 : gads.countP (fun g => decide (g.1.typ = typAB2)) ≤
      2 * GP.countP (fun p => decide (p.1.1.typ = typAB2)) + 1 :=
    lz_keypair_count (fun g : Tile × ℕ => g.1.typ) gads GP Gl hGperm hGkey hGnd typAB2
  have c3 : gads.countP (fun g => decide (g.1.typ = typAB3)) ≤
      2 * GP.countP (fun p => decide (p.1.1.typ = typAB3)) + 1 :=
    lz_keypair_count (fun g : Tile × ℕ => g.1.typ) gads GP Gl hGperm hGkey hGnd typAB3
  have hblk' : Qreg.countP (fun q => decide (IsBlk q)) =
      Qreg.countP (fun q => decide (ish q = (1, 2))) := by
    apply List.countP_congr
    intro q hq'
    simp only [decide_eq_true_eq]
    exact ⟨blk_ish, isBlk_of_ish (hq q (List.mem_append_left _ hq')).1.1⟩
  have cB : Qreg.countP (fun q => decide (ish q = (1, 2))) ≤
      2 * QP.countP (fun p => decide (ish p.1 = (1, 2))) + 1 :=
    lz_keypair_count ish Qreg QP QL hQperm hQkey hQnd (1, 2)
  have hIrr : 4 * K ≤ Qirr.length := h210.trans List.countP_le_length
  -- the star pair
  obtain ⟨SP, GP1, hGP1, hSPlen, hSP, hGP1c⟩ :=
    lz_extract GP (fun p => decide (p.1.1.typ = typStar)) 1 (by omega)
  obtain ⟨sp, rfl⟩ := List.length_eq_one_iff.1 hSPlen
  have hsp : sp.1.1.typ = typStar := by simpa using hSP sp (by simp)
  have hGPl : GP.length = 1 + GP1.length := by rw [hGP1.length_eq]; simp; omega
  have e1 : GP1.countP (fun p => decide (p.1.1.typ = typAB1)) =
      GP.countP (fun p => decide (p.1.1.typ = typAB1)) :=
    hGP1c _ (fun x hx => by simp only [decide_eq_true_eq] at hx; simp [hx, typ_ne.2.2.2.1])
  have e2 : GP1.countP (fun p => decide (p.1.1.typ = typAB2)) =
      GP.countP (fun p => decide (p.1.1.typ = typAB2)) :=
    hGP1c _ (fun x hx => by simp only [decide_eq_true_eq] at hx; simp [hx, typ_ne.2.2.2.2.1])
  have e3 : GP1.countP (fun p => decide (p.1.1.typ = typAB3)) =
      GP.countP (fun p => decide (p.1.1.typ = typAB3)) :=
    hGP1c _ (fun x hx => by simp only [decide_eq_true_eq] at hx; simp [hx, typ_ne.2.2.2.2.2])
  -- block pairs and 210-squares
  obtain ⟨BP, QPc, hBP, hBPlen, hBPk, -⟩ :=
    lz_extract QP (fun p => decide (ish p.1 = (1, 2))) ((Ty.card + 899) / 2) (by omega)
  have hQPl : QP.length = (Ty.card + 899) / 2 + QPc.length := by
    rw [hBP.length_eq, List.length_append, hBPlen]
  obtain ⟨H, Qr, hHp, hHlen, hHk, -⟩ :=
    lz_extract Qirr (fun q => decide (q.2.1 = q.1 + 210)) (4 * K) h210
  have hQrl : Qirr.length = 4 * K + Qr.length := by
    rw [hHp.length_eq, List.length_append, hHlen]
  -- numbers of absorber pairs
  generalize ha1 : GP.countP (fun p => decide (p.1.1.typ = typAB1)) = a1 at c1 e1
  generalize ha2 : GP.countP (fun p => decide (p.1.1.typ = typAB2)) = a2 at c2 e2
  generalize ha3 : GP.countP (fun p => decide (p.1.1.typ = typAB3)) = a3 at c3 e3
  obtain ⟨w1, w2, w3, hw, hw1, hw2, hw3, hw1', hw2', hw3'⟩ : ∃ w1 w2 w3 : ℕ,
      1 + w1 + w2 + w3 + QPc.length = GP.length ∧ 211 + K ≤ w1 ∧ 211 + K ≤ 2 * w2 ∧
      211 + K ≤ 2 * w3 ∧ w1 ≤ a1 ∧ w2 ≤ a2 ∧ w3 ≤ a3 := by
    have hlb := Nat.div_mul_le_self (Ty.card + 899) 2
    refine ⟨min a1 (GP.length - 1 - QPc.length - 2 * ((K + 212) / 2)),
      min a2 (GP.length - 1 - QPc.length - min a1 (GP.length - 1 - QPc.length -
        2 * ((K + 212) / 2)) - (K + 212) / 2),
      GP.length - 1 - QPc.length - min a1 (GP.length - 1 - QPc.length - 2 * ((K + 212) / 2)) -
        min a2 (GP.length - 1 - QPc.length - min a1 (GP.length - 1 - QPc.length -
        2 * ((K + 212) / 2)) - (K + 212) / 2), ?_⟩
    omega
  -- absorber pairs
  have d12 : ∀ x : (Tile × ℕ) × (Tile × ℕ), decide (x.1.1.typ = typAB1) = true →
      decide (x.1.1.typ = typAB2) = false := fun x hx => by
    simp only [decide_eq_true_eq] at hx; simp [hx, typ_ne.1]
  have d13 : ∀ x : (Tile × ℕ) × (Tile × ℕ), decide (x.1.1.typ = typAB1) = true →
      decide (x.1.1.typ = typAB3) = false := fun x hx => by
    simp only [decide_eq_true_eq] at hx; simp [hx, typ_ne.2.1]
  have d23 : ∀ x : (Tile × ℕ) × (Tile × ℕ), decide (x.1.1.typ = typAB2) = true →
      decide (x.1.1.typ = typAB3) = false := fun x hx => by
    simp only [decide_eq_true_eq] at hx; simp [hx, typ_ne.2.2.1]
  obtain ⟨P1, GP2, hP1, hP1len, hP1k, hGP2c⟩ :=
    lz_extract GP1 (fun p => decide (p.1.1.typ = typAB1)) w1 (by omega)
  obtain ⟨P2, GP3, hP2, hP2len, hP2k, hGP3c⟩ :=
    lz_extract GP2 (fun p => decide (p.1.1.typ = typAB2)) w2 (by rw [hGP2c _ d12]; omega)
  obtain ⟨P3, GPc, hP3, hP3len, hP3k, -⟩ :=
    lz_extract GP3 (fun p => decide (p.1.1.typ = typAB3)) w3
      (by rw [hGP3c _ d23, hGP2c _ d13]; omega)
  have hGPcl : GPc.length = QPc.length := by
    have := hP1.length_eq; have := hP2.length_eq; have := hP3.length_eq
    simp only [List.length_append] at *
    omega
  -- membership in GP
  have sGP1 : ∀ p ∈ GP1, p ∈ GP := fun p h => hGP1.symm.subset (List.mem_append_right _ h)
  have sP1 : ∀ p ∈ P1, p ∈ GP := fun p h => sGP1 p (hP1.symm.subset (List.mem_append_left _ h))
  have sGP2 : ∀ p ∈ GP2, p ∈ GP := fun p h => sGP1 p (hP1.symm.subset (List.mem_append_right _ h))
  have sP2 : ∀ p ∈ P2, p ∈ GP := fun p h => sGP2 p (hP2.symm.subset (List.mem_append_left _ h))
  have sGP3 : ∀ p ∈ GP3, p ∈ GP := fun p h => sGP2 p (hP2.symm.subset (List.mem_append_right _ h))
  have sP3 : ∀ p ∈ P3, p ∈ GP := fun p h => sGP3 p (hP3.symm.subset (List.mem_append_left _ h))
  have sGPc : ∀ p ∈ GPc, p ∈ GP := fun p h => sGP3 p (hP3.symm.subset (List.mem_append_right _ h))
  have sSP : sp ∈ GP := hGP1.symm.subset (by simp)
  have sBP : ∀ p ∈ BP, p ∈ QP := fun p h => hBP.symm.subset (List.mem_append_left _ h)
  have sQPc : ∀ p ∈ QPc, p ∈ QP := fun p h => hBP.symm.subset (List.mem_append_right _ h)
  -- the gadget families
  have famG : ∀ (P : List ((Tile × ℕ) × (Tile × ℕ))) (τ : (Fin 4 → ℤ) × (Fin 4 → ℤ)),
      (∀ p ∈ P, p ∈ GP) → (∀ p ∈ P, decide (p.1.1.typ = τ) = true) →
      ∀ g ∈ flatP P, GOk g ∧ g.1.typ = τ := by
    intro P τ hs hk
    apply flatP_prop (Q := fun g => GOk g ∧ g.1.typ = τ)
    intro p hp
    have h1 := hGPmem p (hs p hp)
    have h2 := hGkey p (hs p hp)
    have h3 := hk p hp
    simp only [decide_eq_true_eq] at h3
    exact ⟨⟨(hg _ h1.1).1, h3⟩, ⟨(hg _ h1.2).1, h2 ▸ h3⟩⟩
  -- the blocks
  have hBl : ∀ q ∈ flatP BP, IsBlk q ∧ SQ N q := by
    apply flatP_prop (Q := fun q => IsBlk q ∧ SQ N q)
    intro p hp
    have h1 := hQPmem p (sBP p hp)
    have h2 := hQkey p (sBP p hp)
    have h3 := hBPk p hp
    simp only [decide_eq_true_eq] at h3
    have q1 := hq _ (List.mem_append_left _ h1.1)
    have q2 := hq _ (List.mem_append_left _ h1.2)
    exact ⟨⟨isBlk_of_ish q1.1.1 h3, q1⟩, ⟨isBlk_of_ish q2.1.1 (h2 ▸ h3), q2⟩⟩
  have hHq : ∀ q ∈ H, q.2.1 = q.1 + 210 ∧ SQ N q := by
    intro q h
    refine ⟨by simpa using hHk q h, hq q (List.mem_append_right _ ?_)⟩
    exact hHp.symm.subset (List.mem_append_left _ h)
  have hRq : ∀ q ∈ Qr ++ QL, SQ N q := by
    intro q h
    rcases List.mem_append.1 h with h | h
    · exact hq q (List.mem_append_right _ (hHp.symm.subset (List.mem_append_right _ h)))
    · exact hq q (List.mem_append_left _ (hQLmem q h))
  have hXq : ∀ g ∈ sp.1 :: sp.2 :: Gl, GOk g ∧ ∀ i, |g.1.typ.1 i| ≤ M ∧ |g.1.typ.2 i| ≤ M := by
    intro g h
    have : g ∈ gads := by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      exacts [(hGPmem sp sSP).1, (hGPmem sp sSP).2, hGLmem g h]
    exact ⟨(hg g this).1, (hg g this).2.2⟩
  have hm2 := Nat.div_mul_le_self (Ty.card + 899) 2
  have hm3 : Ty.card + 898 ≤ 2 * ((Ty.card + 899) / 2) := by omega
  obtain ⟨gsA, okA, sumA, eA⟩ := lz_absorb N K M sp.1 sp.2 Gl (flatP P1) (flatP P2) (flatP P3)
    (flatP BP) H (Qr ++ QL) hXq hsp (famG P1 typAB1 sP1 hP1k) (famG P2 typAB2 sP2 hP2k)
    (famG P3 typAB3 sP3 hP3k) hBl hHq hRq hHlen (by rw [flatP_len]; omega)
    (by rw [flatP_len]; omega) (by rw [flatP_len]; omega) (by rw [flatP_len]; omega)
    (by
      have := hP1.length_eq; have := hP2.length_eq; have := hP3.length_eq
      simp only [flatP_len, List.length_append] at *
      omega) hK (le_trans (Nat.mul_le_mul_left _ (by omega)) hM)
  -- the exact cancellation
  obtain ⟨gsC, okC, sumC, permC⟩ := cancel_pairs GPc QPc hGPcl
    (fun p hp => ⟨(hg _ (hGPmem p (sGPc p hp)).1).1, (hg _ (hGPmem p (sGPc p hp)).2).1,
      hGkey p (sGPc p hp)⟩)
    (fun p hp => ⟨(hq _ (List.mem_append_left _ (hQPmem p (sQPc p hp)).1)).1.1,
      (hq _ (List.mem_append_left _ (hQPmem p (sQPc p hp)).2)).1.1, hQkey p (sQPc p hp)⟩)
  refine ⟨gsA ++ gsC, ?_, ?_, ?_⟩
  · intro g hg'
    rcases List.mem_append.1 hg' with h | h
    exacts [okA g h, okC g h]
  · rw [List.map_append, List.sum_append, sumA, sumC, add_zero]
  · rw [List.flatMap_append, ← Multiset.coe_eq_coe, ← Multiset.coe_add, eA,
      Multiset.coe_eq_coe.2 permC, ← Multiset.coe_add, gm_pairs, sm_pairs, List.flatMap_append,
      ← Multiset.coe_add, ← Multiset.coe_add]
    change _ = gmS gads + (smS Qreg + smS Qirr)
    have eG := gmS_perm hGperm
    have eGP := gmS_perm (flatP_perm hGP1)
    have eGP1 := gmS_perm (flatP_perm hP1)
    have eGP2 := gmS_perm (flatP_perm hP2)
    have eGP3 := gmS_perm (flatP_perm hP3)
    have eQ := smS_perm hQperm
    have eQP := smS_perm (flatP_perm hBP)
    have eI := smS_perm hHp
    simp only [flatP_append, flatP_single, gmS_append, gmS_cons, gmS_nil, smS_append,
      add_zero] at eG eGP eGP1 eGP2 eGP3 eQ eQP eI ⊢
    refine Multiset.ext.2 fun a => ?_
    have c0 := congrArg (Multiset.count a) eG
    have c1 := congrArg (Multiset.count a) eGP
    have c2 := congrArg (Multiset.count a) eGP1
    have c3 := congrArg (Multiset.count a) eGP2
    have c4 := congrArg (Multiset.count a) eGP3
    have c5 := congrArg (Multiset.count a) eQ
    have c6 := congrArg (Multiset.count a) eQP
    have c7 := congrArg (Multiset.count a) eI
    simp only [Multiset.count_add] at c0 c1 c2 c3 c4 c5 c6 c7 ⊢
    omega

end PowerProducts
