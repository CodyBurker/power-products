import PowerProducts.M3Interfaces
import PowerProducts.M3Specs

/-!
# Node X: `exp_partition_m3` (`research/m3_proof.md` §2.2–§2.5, Lemmas 4–9)

Scratch file. Proves `M3I.XSpec` from the ladder and window specs (both proven in
`PowerProducts/M3Specs.lean`):

* `xSpec_of (hL : M3I.LadderSpec) (hW : M3I.WindowSpec) : M3I.XSpec`
* `xSpec : M3I.XSpec` (with `ladderSpec`, `windowSpec` of `PowerProducts/M3Specs.lean`)

Proof (as in the document): `B := hi − D` with `D` the ladder length (`LadderSpec`; `RoomOK`
gives `B ≥ A + 100 ≥ Atop`); `L` := the elements of `E` up to `B`, in increasing order;
`gp_aux` on `L` (with its clause 6: a leftover lies below every square of its gap); the
leftovers go to `WindowSpec`; the twinless count is split into the irregular gap squares
(≤ 3: one containing the pair that straddles `Atop`, one gap-1 square with one pair on each side
of `Atop`, one containing `kh`; a non-block gap square entirely above `Atop` is impossible by
clause 6), the window squares (≤ |LP| + 5 ≤ 15 shapes) and the regular gap squares of gap
`g ≤ 10`, whose distinct shapes give a `HullFit` (`k g` = number of distinct shapes).
-/

namespace PowerProducts
namespace M3I
namespace XP

/-! ## Generic list helpers -/

theorem pw_mem {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (h.1 _ hb'))
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inr (Or.inr (h.1 _ ha'))
      · exact pw_mem h.2 ha' hb'

theorem filter_len_le_one {α : Type*} (P : α → Bool) :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, P a → P b → a = b) → (l.filter P).length ≤ 1
  | [], _, _ => by simp
  | x :: l, hnd, h => by
    rw [List.nodup_cons] at hnd
    have ih := filter_len_le_one P l hnd.2
      (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    rw [List.filter_cons]
    split_ifs with hx
    · have : l.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha hPa
        have := h x List.mem_cons_self a (List.mem_cons_of_mem _ ha) hx hPa
        exact hnd.1 (this ▸ ha)
      simp [this]
    · exact ih

theorem filter_len_le_of_imp3 {α : Type*} (P Q1 Q2 Q3 : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, P a → Q1 a ∨ Q2 a ∨ Q3 a) →
      (l.filter P).length ≤ (l.filter Q1).length + (l.filter Q2).length + (l.filter Q3).length
  | [], _ => by simp
  | x :: l, h => by
    have ih := filter_len_le_of_imp3 P Q1 Q2 Q3 l (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons]
    split_ifs <;> (try simp only [List.length_cons]) <;> first | omega | (exfalso; tauto)

theorem countP_split {α : Type*} (p q : α → Bool) :
    ∀ (l : List α), l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x)
  | [] => by simp
  | x :: l => by
    have ih := countP_split p q l
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

theorem card_oddKeys_le_toFinset {β : Type*} [DecidableEq β] (l : List β) :
    (oddKeys l).card ≤ l.toFinset.card := Finset.card_filter_le _ _

theorem card_oddKeys_le_length {β : Type*} [DecidableEq β] (l : List β) :
    (oddKeys l).card ≤ l.length := (card_oddKeys_le_toFinset l).trans (List.toFinset_card_le l)

/-- Splitting the distinct keys of a list by an integer label in `[s, s + m)`. -/
theorem card_toFinset_split {α β : Type*} [DecidableEq β] (f : α → β) (key : α → ℕ) :
    ∀ (m s : ℕ) (l : List α), (∀ x ∈ l, s ≤ key x ∧ key x < s + m) →
      (l.map f).toFinset.card ≤
        ((List.range' s m).map (fun g => ((l.filter (fun x => key x = g)).map f).toFinset.card)).sum
  | 0, s, l, h => by
    cases l with
    | nil => simp
    | cons x l => have := h x List.mem_cons_self; omega
  | m + 1, s, l, h => by
    have ih := card_toFinset_split f key m (s + 1) (l.filter (fun x => key x ≠ s)) (by
      intro x hx
      rw [List.mem_filter] at hx
      have := h x hx.1
      have h2 : key x ≠ s := by simpa using hx.2
      omega)
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    have hsub : (l.map f).toFinset ⊆ ((l.filter (fun x => key x = s)).map f).toFinset ∪
        ((l.filter (fun x => key x ≠ s)).map f).toFinset := by
      intro b hb
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_union] at hb ⊢
      obtain ⟨x, hx, rfl⟩ := hb
      by_cases hk : key x = s
      · exact Or.inl ⟨x, ⟨hx, by simpa using hk⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, by simpa using hk⟩, rfl⟩
    have heq : (List.range' (s + 1) m).map (fun g =>
          (((l.filter (fun x => key x ≠ s)).filter (fun x => key x = g)).map f).toFinset.card) =
        (List.range' (s + 1) m).map (fun g =>
          ((l.filter (fun x => key x = g)).map f).toFinset.card) := by
      apply List.map_congr_left
      intro g hg
      rw [List.mem_range'_1] at hg
      rw [List.filter_filter]
      congr 3
      apply List.filter_congr
      intro x _
      by_cases hk : key x = g
      · simp [hk]; omega
      · simp [hk]
    rw [heq] at ih
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- One representative per key. -/
theorem dedup_key {α β : Type*} [DecidableEq β] (f : α → β) (l : List α) :
    (l.pwFilter (fun x y => f x ≠ f y)).Sublist l ∧
      (l.pwFilter (fun x y => f x ≠ f y)).Pairwise (fun x y => f x ≠ f y) ∧
      (l.pwFilter (fun x y => f x ≠ f y)).length = (l.map f).toFinset.card := by
  set T := l.pwFilter (fun x y => f x ≠ f y)
  have hpw : T.Pairwise (fun x y => f x ≠ f y) := List.pairwise_pwFilter l
  refine ⟨List.pwFilter_sublist l, hpw, ?_⟩
  have hnd : (T.map f).Nodup := List.pairwise_map.2 hpw
  have hfs : (T.map f).toFinset = (l.map f).toFinset := by
    ext b
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, List.pwFilter_subset l hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      by_contra hne
      push Not at hne
      have h1 : ∀ y ∈ T, f x ≠ f y := fun y hy h => hne y hy h.symm
      have h2 := (List.forall_mem_pwFilter (R := fun x y => f x ≠ f y)
        (fun {a b c} h => by by_cases hab : f a = f b <;> simp_all) x l).1 h1
      exact h2 x hx rfl
  rw [← List.length_map (f := f), ← List.toFinset_card_of_nodup hnd, hfs]

/-! ## Parity helpers -/

theorem countP_odd_range' (s : ℕ) : ∀ m : ℕ,
    (List.range' s (2 * m)).countP (fun x => x % 2 = 1) = m
  | 0 => by simp
  | m + 1 => by
    have ih := countP_odd_range' s m
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, ← List.range'_append, List.countP_append, ih]
    simp only [List.range'_succ, List.range'_zero, List.countP_cons, List.countP_nil]
    split_ifs <;> simp_all <;> omega

theorem countP_odd_sq (q : Quad) (h : IsSq q) :
    (sqList q).countP (fun x => x % 2 = 1) % 2 = 0 := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [IsSq] at h
  simp only [sqList, List.countP_cons, List.countP_nil]
  split_ifs <;> simp_all <;> omega

theorem countP_odd_flat_sq : ∀ (SQ : List Quad), (∀ q ∈ SQ, IsSq q) →
    (SQ.flatMap sqList).countP (fun x => x % 2 = 1) % 2 = 0
  | [], _ => by simp
  | q :: SQ, h => by
    have ih := countP_odd_flat_sq SQ (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hq := countP_odd_sq q (h q List.mem_cons_self)
    rw [List.flatMap_cons, List.countP_append]
    omega

theorem countP_odd_pcells : ∀ (LP : List (ℕ × ℕ)),
    (LP.flatMap pcells).countP (fun x => x % 2 = 1) % 2 =
      (LP.filter (fun p => p.2 % 2 = 1)).length % 2
  | [] => by simp
  | p :: LP => by
    have ih := countP_odd_pcells LP
    rw [List.flatMap_cons, List.countP_append, List.filter_cons]
    obtain ⟨a, g⟩ := p
    simp only [pcells, List.countP_cons, List.countP_nil]
    split_ifs <;> simp_all <;> omega

/-- At most ten leftovers (Lemma 6(d) and §2.4). -/
theorem LP_length_le (LP : List (ℕ × ℕ)) (hnd : (LP.map Prod.snd).Nodup)
    (hg : ∀ p ∈ LP, 1 ≤ p.2 ∧ p.2 ≤ 20)
    (hbig : (LP.filter (fun p => 10 < p.2)).length ≤ 1)
    (hodd : (LP.filter (fun p => p.2 % 2 = 1)).length % 2 = 0)
    (hev : (LP.filter (fun p => p.2 % 2 = 0)).length % 2 = 0) : LP.length ≤ 10 := by
  have small : ∀ (P : ℕ → Prop) [DecidablePred P] (S : Finset ℕ),
      (∀ p ∈ LP, P p.2 → p.2 ∈ S) →
      LP.countP (fun p => decide (P p.2)) ≤ S.card := by
    intro P _ S hS
    rw [List.countP_eq_length_filter]
    have hnd' : ((LP.filter (fun p => decide (P p.2))).map Prod.snd).Nodup :=
      hnd.sublist ((List.filter_sublist).map _)
    rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup hnd']
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨p, ⟨hp, hP⟩, rfl⟩ := hx
    exact hS p hp hP
  have c1 := small (fun g => g % 2 = 1 ∧ g ≤ 10) {1, 3, 5, 7, 9} (by
    intro p hp hP; have := hg p hp
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have c2 := small (fun g => g % 2 = 0 ∧ g ≤ 10) {2, 4, 6, 8, 10} (by
    intro p hp hP; have := hg p hp
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have e1 := countP_split (fun p : ℕ × ℕ => decide (p.2 % 2 = 1)) (fun p => decide (p.2 ≤ 10)) LP
  have e2 := countP_split (fun p : ℕ × ℕ => decide (p.2 % 2 = 0)) (fun p => decide (p.2 ≤ 10)) LP
  have e3 := countP_split (fun p : ℕ × ℕ => decide (10 < p.2)) (fun p => decide (p.2 % 2 = 1)) LP
  have e4 := countP_split (fun _ : ℕ × ℕ => true) (fun p => decide (p.2 % 2 = 1)) LP
  rw [← List.countP_eq_length_filter] at hbig hodd hev
  have k1 : LP.countP (fun p => decide (p.2 % 2 = 1) && decide (p.2 ≤ 10)) =
      LP.countP (fun p => decide (p.2 % 2 = 1 ∧ p.2 ≤ 10)) :=
    List.countP_congr (fun x _ => by simp)
  have k2 : LP.countP (fun p => decide (p.2 % 2 = 0) && decide (p.2 ≤ 10)) =
      LP.countP (fun p => decide (p.2 % 2 = 0 ∧ p.2 ≤ 10)) :=
    List.countP_congr (fun x _ => by simp)
  have k3 : LP.countP (fun p => decide (p.2 % 2 = 1) && !decide (p.2 ≤ 10)) =
      LP.countP (fun p => decide (10 < p.2) && decide (p.2 % 2 = 1)) :=
    List.countP_congr (fun x _ => by simp; omega)
  have k4 : LP.countP (fun p => decide (p.2 % 2 = 0) && !decide (p.2 ≤ 10)) =
      LP.countP (fun p => decide (10 < p.2) && !decide (p.2 % 2 = 1)) :=
    List.countP_congr (fun x _ => by simp; omega)
  have k5 : LP.countP (fun p => true && decide (p.2 % 2 = 1)) =
      LP.countP (fun p => decide (p.2 % 2 = 1)) := List.countP_congr (fun x _ => by simp)
  have k6 : LP.countP (fun p => true && !decide (p.2 % 2 = 1)) =
      LP.countP (fun p => decide (p.2 % 2 = 0)) := List.countP_congr (fun x _ => by simp)
  have hlen : LP.countP (fun _ => true) = LP.length := by simp
  have c1' : LP.countP (fun p => decide (p.2 % 2 = 1 ∧ p.2 ≤ 10)) ≤ 5 := c1.trans (by decide)
  have c2' : LP.countP (fun p => decide (p.2 % 2 = 0 ∧ p.2 ≤ 10)) ≤ 5 := c2.trans (by decide)
  omega

/-! ## The gap pairing of `E ∩ [1, B]` -/

/-- `x < y` are consecutive elements of `E`. -/
def Consec (E : List ℕ) (x y : ℕ) : Prop :=
  x ∈ E ∧ y ∈ E ∧ x < y ∧ ∀ z ∈ E, x < z → z < y → False

theorem consec_unique {E : List ℕ} {x y x' y' c : ℕ} (h : Consec E x y) (h' : Consec E x' y')
    (h1 : x ≤ c) (h2 : c < y) (h3 : x' ≤ c) (h4 : c < y') : x = x' ∧ y = y' := by
  obtain ⟨hx, hy, hxy, hz⟩ := h
  obtain ⟨hx', hy', hxy', hz'⟩ := h'
  have e1 : x = x' := by
    rcases lt_trichotomy x x' with h | h | h
    · exact (hz x' hx' h (by omega)).elim
    · exact h
    · exact (hz' x hx h (by omega)).elim
  subst e1
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy y y' with h | h | h
  · exact (hz' y hy (by omega) h).elim
  · exact h
  · exact (hz y' hy' (by omega) h).elim

/-- The setting of the gap pairing: `L` lists `E ∩ [1, B]` increasingly, `(Atop, hi] ⊂ E`,
the gap facts of node E, and the output `SQ, LP` of `gp_aux` on `L`. -/
structure GSet (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ)) :
    Prop where
  hL : ∀ x, x ∈ L ↔ x ∈ E ∧ x ≤ B
  hsort : L.Pairwise (· < ·)
  htop : ∀ x, Atop < x → x ≤ hi → x ∈ E
  hAB : Atop ≤ B
  hBhi : B ≤ hi
  hlo : ∀ x ∈ E, (A + 5) / 6 ≤ x
  hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → (∀ y, a < y → y < b → y ∉ E) →
      (∀ y, a < y → y < b → Nat.Coprime y 210 → y = kh) ∧
      (b ≤ a + 10 ∨ (a < kh ∧ kh < b ∧ b ≤ a + 20))
  hGP : GPInv L SQ LP

section GapPairing

variable {E L : List ℕ} {A hi Atop kh B : ℕ} {SQ : List Quad} {LP : List (ℕ × ℕ)}

theorem GSet.consec_gap (h : GSet E L A hi Atop kh B SQ LP) {x y : ℕ} (hc : Consec E x y) :
    (∀ z, x < z → z < y → Nat.Coprime z 210 → z = kh) ∧
      (y ≤ x + 10 ∨ (x < kh ∧ kh < y ∧ y ≤ x + 20)) :=
  h.hgap x hc.1 y hc.2.1 hc.2.2.1 (fun z h1 h2 hz => hc.2.2.2 z hz h1 h2)

theorem GSet.nb_consec (h : GSet E L A hi Atop kh B SQ LP) {x y : ℕ} (hp : NbPair L x y) :
    Consec E x y ∧ y ≤ B := by
  obtain ⟨i, h1, h2⟩ := hp
  obtain ⟨hi1, e1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨hi2, e2⟩ := List.getElem?_eq_some_iff.1 h2
  have hpw := List.pairwise_iff_getElem.1 h.hsort
  have hxm : x ∈ L := e1 ▸ List.getElem_mem hi1
  have hym : y ∈ L := e2 ▸ List.getElem_mem hi2
  have hxy : x < y := by
    have := hpw _ _ hi1 hi2 (by omega); rw [e1, e2] at this; exact this
  have hyB := ((h.hL y).1 hym).2
  refine ⟨⟨((h.hL x).1 hxm).1, ((h.hL y).1 hym).1, hxy, ?_⟩, hyB⟩
  intro z hz hxz hzy
  have hzL : z ∈ L := (h.hL z).2 ⟨hz, by omega⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzL
  rcases Nat.lt_or_ge j (2 * i + 1) with hj' | hj'
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hj'' | hj''
    · have := hpw _ _ hj hi1 hj''; rw [e1] at this; omega
    · obtain rfl := hj''
      have : L[2 * i]'hj = x := e1
      omega
  · rcases Nat.lt_or_eq_of_le hj' with hj'' | hj''
    · have := hpw _ _ hi2 hj hj''; rw [e2] at this; omega
    · obtain rfl := hj''
      have : L[2 * i + 1]'hj = y := e2
      omega

theorem GSet.sq_info (h : GSet E L A hi Atop kh B SQ LP) {s : Quad} (hs : s ∈ SQ) :
    ∃ a g q, s = (a, a + g, a + q, a + q + g) ∧ 0 < g ∧ g < q ∧ Consec E a (a + g) ∧
      Consec E (a + q) (a + q + g) ∧ a + q + g ≤ B := by
  obtain ⟨a, g, q, rfl, h0, hq, h1, h2⟩ := h.hGP.2.1 s hs
  exact ⟨a, g, q, rfl, h0, hq, (h.nb_consec h1).1, (h.nb_consec h2).1, (h.nb_consec h2).2⟩

theorem GSet.lp_info (h : GSet E L A hi Atop kh B SQ LP) {p : ℕ × ℕ} (hp : p ∈ LP) :
    0 < p.2 ∧ Consec E p.1 (p.1 + p.2) ∧ p.1 + p.2 ≤ B :=
  ⟨(h.hGP.2.2.1 p hp).1, (h.nb_consec (h.hGP.2.2.1 p hp).2).1,
    (h.nb_consec (h.hGP.2.2.1 p hp).2).2⟩

theorem GSet.cells_nodup (h : GSet E L A hi Atop kh B SQ LP) :
    (SQ.flatMap sqList ++ LP.flatMap pcells).Nodup :=
  h.hGP.1.nodup_iff.1 (h.hsort.imp (fun h => Nat.ne_of_lt h))

theorem GSet.sq_disj (h : GSet E L A hi Atop kh B SQ LP) :
    SQ.Pairwise (fun s t => (sqList s).Disjoint (sqList t)) :=
  (List.nodup_flatMap.1 (List.nodup_append.1 h.cells_nodup).1).2

theorem GSet.sq_nodup (h : GSet E L A hi Atop kh B SQ LP) : SQ.Nodup :=
  h.sq_disj.imp (fun {s t} d hst => by
    subst hst; exact d (show s.1 ∈ sqList s by simp [sqList]) (by simp [sqList]))

theorem GSet.sq_eq_of_common (h : GSet E L A hi Atop kh B SQ LP) {s t : Quad} (hs : s ∈ SQ)
    (ht : t ∈ SQ) {c : ℕ} (hcs : c ∈ sqList s) (hct : c ∈ sqList t) : s = t := by
  rcases pw_mem h.sq_disj hs ht with e | d | d
  · exact e
  · exact (d hcs hct).elim
  · exact (d hct hcs).elim

theorem GSet.sq_lp_disj (h : GSet E L A hi Atop kh B SQ LP) {s : Quad} (hs : s ∈ SQ)
    {p : ℕ × ℕ} (hp : p ∈ LP) {c : ℕ} (hcs : c ∈ sqList s) (hcp : c ∈ pcells p) : False :=
  (List.nodup_append.1 h.cells_nodup).2.2 c (List.mem_flatMap.2 ⟨s, hs, hcs⟩) c
    (List.mem_flatMap.2 ⟨p, hp, hcp⟩) rfl

/-- The square contains a pair `(x, y)` with `x ≤ c < y`. -/
def Pc (c : ℕ) (s : Quad) : Bool :=
  decide ((s.1 ≤ c ∧ c < s.2.1) ∨ (s.2.2.1 ≤ c ∧ c < s.2.2.2))

theorem GSet.pc_unique (h : GSet E L A hi Atop kh B SQ LP) (c : ℕ) {s t : Quad} (hs : s ∈ SQ)
    (ht : t ∈ SQ) (hps : Pc c s) (hpt : Pc c t) : s = t := by
  obtain ⟨a, g, q, rfl, -, -, hc1, hc2, -⟩ := h.sq_info hs
  obtain ⟨b, g', q', rfl, -, -, hd1, hd2, -⟩ := h.sq_info ht
  simp only [Pc, decide_eq_true_eq] at hps hpt
  rcases hps with hps | hps <;> rcases hpt with hpt | hpt
  · have := (consec_unique hc1 hd1 hps.1 hps.2 hpt.1 hpt.2).1
    exact h.sq_eq_of_common hs ht (c := a) (by simp [sqList]) (by simp [sqList, this])
  · have := (consec_unique hc1 hd2 hps.1 hps.2 hpt.1 hpt.2).1
    exact h.sq_eq_of_common hs ht (c := a) (by simp [sqList]) (by simp [sqList, this])
  · have := (consec_unique hc2 hd1 hps.1 hps.2 hpt.1 hpt.2).1
    exact h.sq_eq_of_common hs ht (c := a + q) (by simp [sqList]) (by simp [sqList, this])
  · have := (consec_unique hc2 hd2 hps.1 hps.2 hpt.1 hpt.2).1
    exact h.sq_eq_of_common hs ht (c := a + q) (by simp [sqList]) (by simp [sqList, this])

/-- Gap squares: strictly normalised, min side `1..10` (a gap `> 10` contains `kh`, which only
one pair can). -/
theorem GSet.sq_bounds (h : GSet E L A hi Atop kh B SQ LP) {s : Quad} (hs : s ∈ SQ) :
    SqN s ∧ 1 ≤ sqP s ∧ sqP s ≤ 10 := by
  obtain ⟨a, g, q, rfl, h0, hq, hc1, hc2, -⟩ := h.sq_info hs
  simp only [SqN, sqP, IsSq]
  refine ⟨⟨by omega, by omega, by omega⟩, by omega, ?_⟩
  by_contra hg
  rcases (h.consec_gap hc1).2 with h1 | h1
  · omega
  rcases (h.consec_gap hc2).2 with h2 | h2
  · omega
  have := (consec_unique hc1 hc2 (c := kh) (by omega) (by omega) (by omega) (by omega)).1
  omega

theorem GSet.lp_bounds (h : GSet E L A hi Atop kh B SQ LP) :
    (∀ p ∈ LP, 1 ≤ p.2 ∧ p.2 ≤ 20) ∧ (LP.filter (fun p => 10 < p.2)).length ≤ 1 := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨h0, hc, -⟩ := h.lp_info hp
    rcases (h.consec_gap hc).2 with h1 | h1 <;> omega
  · apply filter_len_le_one _ _ (List.Nodup.of_map _ h.hGP.2.2.2.1)
    intro p hp p' hp' h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    obtain ⟨-, hc, -⟩ := h.lp_info hp
    obtain ⟨-, hc', -⟩ := h.lp_info hp'
    rcases (h.consec_gap hc).2 with g1 | g1
    · omega
    rcases (h.consec_gap hc').2 with g2 | g2
    · omega
    have := consec_unique hc hc' (c := kh) (by omega) (by omega) (by omega) (by omega)
    exact Prod.ext this.1 (by omega)

/-- One pair at most `Atop`, the other above: then the gap is `1`. -/
def Pm (Atop : ℕ) (s : Quad) : Bool := decide (s.2.1 ≤ Atop ∧ Atop < s.2.2.1)

theorem GSet.pm_unique (h : GSet E L A hi Atop kh B SQ LP) {s t : Quad} (hs : s ∈ SQ)
    (ht : t ∈ SQ) (hps : Pm Atop s) (hpt : Pm Atop t) : s = t := by
  have g1 : ∀ u ∈ SQ, Pm Atop u → qgap u = 1 := by
    intro u hu hpu
    obtain ⟨a, g, q, rfl, h0, hq, -, hc2, hB⟩ := h.sq_info hu
    simp only [Pm, decide_eq_true_eq] at hpu
    simp only [qgap]
    by_contra hg
    exact hc2.2.2.2 (a + q + 1) (h.htop _ (by omega) (by have := h.hBhi; omega)) (by omega)
      (by omega)
  have hord := h.hGP.2.2.2.2.1 1
  have hs' : s ∈ SQ.filter (fun u => qgap u = 1) := List.mem_filter.2 ⟨hs, by simp [g1 s hs hps]⟩
  have ht' : t ∈ SQ.filter (fun u => qgap u = 1) := List.mem_filter.2 ⟨ht, by simp [g1 t ht hpt]⟩
  obtain ⟨a, g, q, rfl, -, -, -, -, -⟩ := h.sq_info hs
  obtain ⟨b, g', q', rfl, -, -, -, -, -⟩ := h.sq_info ht
  simp only [Pm, decide_eq_true_eq] at hps hpt
  rcases pw_mem hord hs' ht' with e | e | e
  · exact e
  · simp only at e; omega
  · simp only at e; omega

/-- A gap square entirely above `Atop` is a block (clause 6 of `gp_aux` and hull order). -/
theorem GSet.up_blk (h : GSet E L A hi Atop kh B SQ LP) {s : Quad} (hs : s ∈ SQ)
    (hup : Atop < s.1) : IsBlk s := by
  obtain ⟨a, g, q, rfl, h0, hq, hc1, hc2, hB⟩ := h.sq_info hs
  simp only at hup
  have hBhi := h.hBhi
  have hg : g = 1 := by
    by_contra hg
    exact hc1.2.2.2 (a + 1) (h.htop _ (by omega) (by omega)) (by omega) (by omega)
  subst hg
  have hq2 : q = 2 := by
    by_contra hq2
    have e2 : a + 2 ∈ E := h.htop _ (by omega) (by omega)
    have e3 : a + 3 ∈ E := h.htop _ (by omega) (by omega)
    have e1 : a + 1 ∈ E := h.htop _ (by omega) (by omega)
    have hL2 : a + 2 ∈ L := (h.hL _).2 ⟨e2, by omega⟩
    have hmem := h.hGP.1.subset hL2
    rcases List.mem_append.1 hmem with hm | hm
    · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.1 hm
      obtain ⟨b, g', q', rfl, h0', hq', hd1, hd2, -⟩ := h.sq_info ht
      have hord := h.hGP.2.2.2.2.1 1
      have hs' : (a, a + 1, a + q, a + q + 1) ∈ SQ.filter (fun u => qgap u = 1) :=
        List.mem_filter.2 ⟨hs, by simp [qgap]⟩
      simp only [sqList, List.mem_cons, List.not_mem_nil, or_false] at hct
      rcases hct with e | e | e | e
      · -- a + 2 = b: lower pair (a+2, a+3)
        have hg' : g' = 1 := by
          by_contra hne; exact hd1.2.2.2 (a + 3) e3 (by omega) (by omega)
        subst hg'
        have ht' : (b, b + 1, b + q', b + q' + 1) ∈ SQ.filter (fun u => qgap u = 1) :=
          List.mem_filter.2 ⟨ht, by simp [qgap]⟩
        rcases pw_mem hord hs' ht' with e' | e' | e'
        · simp only [Prod.mk.injEq] at e'; omega
        · simp only at e'; omega
        · simp only at e'; omega
      · -- a + 2 = b + g': then b = a + 1, a common cell
        have hb : b = a + 1 := by
          rcases Nat.lt_or_ge b (a + 1) with hb | hb
          · exact (hd1.2.2.2 (a + 1) e1 hb (by omega)).elim
          · omega
        have := h.sq_eq_of_common hs ht (c := a + 1) (by simp [sqList]) (by simp [sqList, hb])
        simp only [Prod.mk.injEq] at this; omega
      · -- a + 2 = b + q': upper pair (a+2, a+3)
        have hg' : g' = 1 := by
          by_contra hne; exact hd2.2.2.2 (a + 3) e3 (by omega) (by omega)
        subst hg'
        have ht' : (b, b + 1, b + q', b + q' + 1) ∈ SQ.filter (fun u => qgap u = 1) :=
          List.mem_filter.2 ⟨ht, by simp [qgap]⟩
        rcases pw_mem hord hs' ht' with e' | e' | e'
        · simp only [Prod.mk.injEq] at e'; omega
        · simp only at e'; omega
        · simp only at e'; omega
      · -- a + 2 = b + q' + g': then b + q' = a + 1, a common cell
        have hb : b + q' = a + 1 := by
          rcases Nat.lt_or_ge (b + q') (a + 1) with hb | hb
          · exact (hd2.2.2.2 (a + 1) e1 hb (by omega)).elim
          · omega
        have := h.sq_eq_of_common hs ht (c := a + 1) (by simp [sqList]) (by simp [sqList, hb])
        simp only [Prod.mk.injEq] at this; omega
    · obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.1 hm
      obtain ⟨h0p, hcp', -⟩ := h.lp_info hp
      simp only [pcells, List.mem_cons, List.not_mem_nil, or_false] at hcp
      rcases hcp with e | e
      · -- leftover (a+2, a+3) of gap 1 above a square of gap 1: clause 6
        have hp1 : p.2 = 1 := by
          by_contra hne; exact hcp'.2.2.2 (a + 3) e3 (by omega) (by omega)
        have := h.hGP.2.2.2.2.2 p hp _ hs (by simp [qgap, hp1])
        simp only at this; omega
      · have hb : p.1 = a + 1 := by
          rcases Nat.lt_or_ge p.1 (a + 1) with hb | hb
          · exact (hcp'.2.2.2 (a + 1) e1 hb (by omega)).elim
          · omega
        exact h.sq_lp_disj hs hp (c := a + 1) (by simp [sqList]) (by simp [pcells, hb])
  subst hq2
  refine ⟨?_, rfl, rfl⟩
  show a + (a + 2 + 1) = a + 1 + (a + 2)
  omega

/-- Irregular gap squares: meeting `(Atop, B]`, or with `kh` inside a pair. -/
def Irr (Atop kh : ℕ) (s : Quad) : Bool :=
  decide (Atop < s.2.2.2 ∨ (s.1 < kh ∧ kh < s.2.1) ∨ (s.2.2.1 < kh ∧ kh < s.2.2.2))

theorem GSet.irr_len (h : GSet E L A hi Atop kh B SQ LP) :
    ((SQ.filter nonBlk).filter (Irr Atop kh)).length ≤ 3 := by
  have hsub : (SQ.filter nonBlk) ⊆ SQ := fun x hx => (List.mem_filter.1 hx).1
  have hnd : (SQ.filter nonBlk).Nodup := h.sq_nodup.sublist List.filter_sublist
  have hc := filter_len_le_of_imp3 (Irr Atop kh) (Pc Atop) (Pm Atop) (Pc kh) (SQ.filter nonBlk)
    (by
      intro s hs hirr
      have hsSQ := hsub hs
      have hnb : nonBlk s = true := (List.mem_filter.1 hs).2
      by_cases hup : Atop < s.1
      · have := h.up_blk hsSQ hup
        simp [nonBlk, this] at hnb
      obtain ⟨a, g, q, rfl, h0, hq, -, -, -⟩ := h.sq_info hsSQ
      simp only [Irr, Pc, Pm, decide_eq_true_eq] at hirr hup ⊢
      omega)
  have h1 := filter_len_le_one (Pc Atop) _ hnd
    (fun s hs t ht => h.pc_unique Atop (hsub hs) (hsub ht))
  have h2 := filter_len_le_one (Pm Atop) _ hnd
    (fun s hs t ht => h.pm_unique (hsub hs) (hsub ht))
  have h3 := filter_len_le_one (Pc kh) _ hnd
    (fun s hs t ht => h.pc_unique kh (hsub hs) (hsub ht))
  omega

theorem coprime_mod210 (x : ℕ) : Nat.Coprime (x % 210) 210 ↔ Nat.Coprime x 210 := by
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Lemma 3′ in residue form: a gap pair without `kh` inside starts in `R_g` (mod 210). -/
theorem GSet.inR_of_pair (h : GSet E L A hi Atop kh B SQ LP) {a g : ℕ} (hc : Consec E a (a + g))
    (hkh : ¬ (a < kh ∧ kh < a + g)) : inR g (a % 210) = true := by
  rw [inR_iff]
  intro t h1 h2 hcop
  rw [show (a % 210 + t) % 210 = (a + t) % 210 by omega, coprime_mod210] at hcop
  have := (h.consec_gap hc).1 (a + t) (by omega) (by omega) hcop
  omega

/-- **Lemma 9(b) / node X twinless bound for the gap squares.** The non-block gap squares have
at most `Σ_{g ≤ 10} k_g + 3` shapes of odd multiplicity, where `k_g` (the number of distinct
shapes among the regular gap-`g` squares) satisfies `HullFit g ⌈A/6⌉ Atop k_g`. -/
theorem GSet.twin_bound (h : GSet E L A hi Atop kh B SQ LP) :
    ∃ k : ℕ → ℕ, (∀ g, 1 ≤ g → g ≤ 10 → HullFit g ((A + 5) / 6) Atop (k g)) ∧
      (oddKeys ((SQ.filter nonBlk).map ish)).card ≤ ((List.range' 1 10).map k).sum + 3 := by
  set SQnb := SQ.filter nonBlk with hSQnb
  set R := SQnb.filter (fun s => !Irr Atop kh s) with hRdef
  have hRsub : R.Sublist SQ := List.filter_sublist.trans List.filter_sublist
  have hRmem : ∀ s ∈ R, s ∈ SQ ∧ Irr Atop kh s = false := by
    intro s hs
    refine ⟨hRsub.subset hs, ?_⟩
    have := (List.mem_filter.1 hs).2
    simpa using this
  refine ⟨fun g => ((R.filter (fun x => qgap x = g)).map ish).toFinset.card, ?_, ?_⟩
  · intro g hg1 hg10
    set Rg := R.filter (fun x => qgap x = g) with hRg
    obtain ⟨hsub, hpw, hlen⟩ := dedup_key ish Rg
    set T0 := Rg.pwFilter (fun x y => ish x ≠ ish y) with hT0
    have hmem : ∀ s ∈ T0, s ∈ SQ ∧ Irr Atop kh s = false ∧ qgap s = g := by
      intro s hs
      have hs' := hsub.subset hs
      have := (List.mem_filter.1 hs').2
      exact ⟨(hRmem s (List.mem_filter.1 hs').1).1, (hRmem s (List.mem_filter.1 hs').1).2,
        by simpa using this⟩
    have hT0sub : T0.Sublist (SQ.filter (fun x => qgap x = g)) :=
      hsub.trans (hRsub.filter _)
    refine ⟨T0.map (fun s => (s.1, s.2.2.1 - s.1)), by rw [List.length_map, hlen], ?_, ?_, ?_, ?_⟩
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
    · rw [List.map_map]
      refine List.pairwise_map.2 (hpw.imp_of_mem ?_)
      intro s t hs ht hst
      obtain ⟨hsSQ, -, hqs⟩ := hmem s hs
      obtain ⟨htSQ, -, hqt⟩ := hmem t ht
      obtain ⟨a, g', q, rfl, -, -, -, -, -⟩ := h.sq_info hsSQ
      obtain ⟨b, g'', q', rfl, -, -, -, -, -⟩ := h.sq_info htSQ
      simp only [qgap, Function.comp_apply] at hqs hqt ⊢
      intro heq
      apply hst
      simp only [ish, Prod.mk.injEq]
      constructor <;> push_cast <;> omega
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
  · have hperm : (SQnb.filter (Irr Atop kh) ++ R).Perm SQnb := List.filter_append_perm _ _
    rw [← oddKeys_perm (hperm.map ish), List.map_append]
    refine (card_oddKeys_append_le _ _).trans ?_
    have h1 : (oddKeys ((SQnb.filter (Irr Atop kh)).map ish)).card ≤ 3 := by
      have := card_oddKeys_le_length ((SQnb.filter (Irr Atop kh)).map ish)
      rw [List.length_map] at this
      have h3 : (SQnb.filter (Irr Atop kh)).length ≤ 3 := h.irr_len
      omega
    have h2 : (oddKeys (R.map ish)).card ≤ ((List.range' 1 10).map
        (fun g => ((R.filter (fun x => qgap x = g)).map ish).toFinset.card)).sum :=
      (card_oddKeys_le_toFinset (R.map ish)).trans
        (card_toFinset_split ish qgap 10 1 R (by
          intro x hx
          have := h.sq_bounds (hRmem x hx).1
          simp only [sqP] at this
          have e : qgap x = x.2.1 - x.1 := rfl
          omega))
    omega

end GapPairing

end XP

namespace XP

theorem length_flat_pcells : ∀ (LP : List (ℕ × ℕ)), (LP.flatMap pcells).length = 2 * LP.length
  | [] => by simp
  | p :: LP => by
    rw [List.flatMap_cons, List.length_append, length_flat_pcells LP]
    simp [pcells]; ring

theorem len_filter_parity : ∀ (LP : List (ℕ × ℕ)),
    (LP.filter (fun p => p.2 % 2 = 1)).length + (LP.filter (fun p => p.2 % 2 = 0)).length =
      LP.length
  | [] => by simp
  | p :: LP => by
    have ih := len_filter_parity LP
    simp only [List.filter_cons, List.length_cons]
    split_ifs <;> simp_all <;> omega

theorem blk_sqn {q : Quad} (h : IsBlk q) : SqN q := ⟨h.1, by have := h.2; omega, by
  have := h.2; omega⟩

end XP

/-- **Node X (`exp_partition_m3`)** from the ladder and window specs. -/
theorem xSpec_of (hL : LadderSpec) (hW : WindowSpec) : XSpec := by
  intro A hi Atop kh Del E hA hhi hroom hEnd hE4 hEodd hEF
  obtain ⟨-, hAAt, hAt100, -, hEmem, hEtop, -, -, hEgap⟩ := hEF
  have hNEED : 12179 < hi - (A + 5) / 6 := by omega
  obtain ⟨D, hD4, hDle, hLad⟩ := hL (hi - (A + 5) / 6) hNEED
  have hroom' := hroom
  unfold RoomOK at hroom'
  obtain ⟨blk0, Lad, Fill, P0, hLperm, hb0, hLadsq, hFill, hFl, hnsq, h42, hNEEDsum, hC⟩ :=
    hLad (hi - D)
  set B := hi - D with hBdef
  have hBA : A + 100 ≤ B := by omega
  have hDhi : D ≤ hi := by omega
  have hEtop' : ∀ x, Atop < x → x ≤ hi → x ∈ E := fun x h1 h2 => hEtop x (by omega) h2 (by omega)
  have hlo : ∀ x ∈ E, (A + 5) / 6 ≤ x := fun x hx => by have := hEmem x hx; omega
  -- `L` = the elements of `E` up to `B`, increasing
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
  have hLlen : L.length % 4 = 0 := by omega
  have hodd := hEperm.countP_eq (fun x => decide (x % 2 = 1))
  rw [List.countP_append] at hodd
  have hc := XP.countP_odd_range' (B + 1) (D / 2)
  rw [show 2 * (D / 2) = D by omega] at hc
  have hLodd : L.countP (fun x => decide (x % 2 = 1)) % 2 = 0 := by omega
  -- gap pairing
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
  -- windows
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
  obtain ⟨k, hk, htw⟩ := G.twin_bound
  -- the partition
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
    h42 hNEED, hnsq, hNEEDsum, hC, ?_, ?_, k, hk, ?_⟩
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
  · unfold twinlessNB
    rw [List.filter_append, List.map_append]
    refine (card_oddKeys_append_le _ _).trans ?_
    have := (XP.card_oddKeys_le_toFinset ((SQW.filter nonBlk).map ish)).trans hWcard
    omega

/-- **Node X proven:** `M3I.XSpec` from the proven ladder and window specs
(`ladderSpec`, `windowSpec`, `PowerProducts/M3Specs.lean`). -/
theorem xSpec : XSpec := xSpec_of ladderSpec windowSpec

end M3I
end PowerProducts

#print axioms PowerProducts.M3I.xSpec_of
#print axioms PowerProducts.M3I.xSpec
