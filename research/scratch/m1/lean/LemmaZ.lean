import PowerProducts.AbsorbAll

namespace PowerProducts

open scoped List

/-! ## Generic list helpers -/

theorem lz_split2 {α : Type*} (l : List α) (a b : ℕ) (h : l.length = a + b) :
    ∃ l1 l2, l = l1 ++ l2 ∧ l1.length = a ∧ l2.length = b :=
  ⟨l.take a, l.drop a, (List.take_append_drop a l).symm, by simp; omega, by simp; omega⟩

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


theorem lz_cons_split {α : Type*} (l : List α) (b : ℕ) (h : l.length = b + 1) :
    ∃ x l', l = x :: l' ∧ l'.length = b := by
  cases l with
  | nil => simp at h
  | cons x l' => exact ⟨x, l', rfl, by simpa using h⟩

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
  have hGPl' : GP.length = 1 + GP1.length := hGPl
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
  sorry

end PowerProducts
