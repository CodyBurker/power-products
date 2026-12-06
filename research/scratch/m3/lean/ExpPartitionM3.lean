import PowerProducts.M3Interfaces
import PowerProducts.M3Specs

/-!
# Node X: `exp_partition_m3` (`research/m3_proof.md` §2.2–§2.5, Lemmas 4–9)

Scratch file. Proves `M3I.XSpec` from the ladder spec (and the window spec, now proven as
`windowSpec` in `PowerProducts/M3Specs.lean`):

* `xSpec_of (hL : M3I.LadderSpec) (hW : M3I.WindowSpec) : M3I.XSpec`
* `xSpec_of_ladder (hL : M3I.LadderSpec) : M3I.XSpec`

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

end XP

theorem xSpec_of (hL : LadderSpec) (hW : WindowSpec) : XSpec := by
  sorry

/-- With the proven window spec (`windowSpec`, `PowerProducts/M3Specs.lean`). -/
theorem xSpec_of_ladder (hL : LadderSpec) : XSpec := xSpec_of hL windowSpec

end M3I
end PowerProducts

#print axioms PowerProducts.M3I.xSpec_of
#print axioms PowerProducts.M3I.xSpec_of_ladder
