import PowerProducts.Rough

/-!
# Near rough cells (scratch, M1; `research/asymptotic_proof.md` §3.2)

* `exists_rough_in`: an interval `(a, b]` with `35·|F| + 106 < 8(b − a)` contains a 7-rough
  number outside the list `F`.
* `near_rough`: greedy choice of pairwise distinct rough cells `o(e)` in `(A/6, A]`, avoiding a
  forbidden list, each 7..D above `e` (if `e + D ≤ A`) or 7..D below `e` (otherwise).
-/

namespace PowerProducts

/-- Φ(b) ≤ Φ(a) + #(rough numbers in (a, b]). -/
theorem roughCount_le_add_card_Ioc (a b : ℕ) :
    roughCount b ≤
      roughCount a + ((Finset.Ioc a b).filter (fun k => Nat.Coprime k 210)).card := by
  rw [roughCount_eq_card, roughCount_eq_card]
  calc ((Finset.Icc 1 b).filter (fun k => Nat.Coprime k 210)).card
      ≤ ((Finset.Icc 1 a ∪ Finset.Ioc a b).filter (fun k => Nat.Coprime k 210)).card := by
        apply Finset.card_le_card
        apply Finset.filter_subset_filter
        intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
    _ ≤ _ := by
        rw [Finset.filter_union]
        exact Finset.card_union_le _ _

/-- A fresh rough number in `(a, b]`, avoiding `F`, when the interval is long enough. -/
theorem exists_rough_in (a b : ℕ) (F : List ℕ) (h : 35 * F.length + 106 < 8 * (b - a)) :
    ∃ o, a < o ∧ o ≤ b ∧ Nat.Coprime o 210 ∧ o ∉ F := by
  by_contra hno
  push Not at hno
  have hsub : (Finset.Ioc a b).filter (fun k => Nat.Coprime k 210) ⊆ F.toFinset := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
    exact List.mem_toFinset.2 (hno k hk.1.1 hk.1.2 hk.2)
  have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le F)
  have h1 := roughCount_le_add_card_Ioc a b
  have hb := (roughCount_bound b).1
  have ha := (roughCount_bound a).2.1
  omega

/-- The window condition: `o` is 7..D above `e` when `e + D ≤ A`, otherwise 7..D below `e`. -/
def nearOK (A D e o : ℕ) : Prop :=
  if e + D ≤ A then e + 7 ≤ o ∧ o ≤ e + D else o + 7 ≤ e ∧ e ≤ o + D

/-- One step: a fresh rough cell in the window of a single `e`. -/
theorem near_rough_one (A D e : ℕ) (forb : List ℕ)
    (hD : 6 * D ≤ 5 * A / 2) (he : A / 6 < e ∧ e ≤ A + 99)
    (hcount : 35 * forb.length + 106 + 8 * 98 < 8 * D) :
    ∃ o, o ∉ forb ∧ Nat.Coprime o 210 ∧ A / 6 < o ∧ o ≤ A ∧ nearOK A D e o := by
  unfold nearOK
  by_cases hc : e + D ≤ A
  · obtain ⟨o, h1, h2, h3, h4⟩ := exists_rough_in (e + 6) (e + D) forb (by omega)
    exact ⟨o, h4, h3, by omega, by omega, by simp only [hc, ↓reduceIte]; omega⟩
  · obtain ⟨o, h1, h2, h3, h4⟩ :=
      exists_rough_in (e - D - 1) (min (e - 7) A) forb (by omega)
    exact ⟨o, h4, h3, by omega, by omega, by simp only [hc, ↓reduceIte]; omega⟩

theorem near_rough (A D : ℕ) (forb : List ℕ) (S : List ℕ)
    (hD : 6 * D ≤ 5 * A / 2)
    (hS : ∀ e ∈ S, A / 6 < e ∧ e ≤ A + 99)
    (hcount : 35 * (S.length + forb.length) + 8 * 106 + 200 < 8 * D) :
    ∃ O : List ℕ, O.length = S.length ∧ O.Nodup ∧ (∀ o ∈ O, o ∉ forb) ∧
      ∀ p ∈ S.zip O, Nat.Coprime p.2 210 ∧ A / 6 < p.2 ∧ p.2 ≤ A ∧ nearOK A D p.1 p.2 := by
  induction S generalizing forb with
  | nil => exact ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
  | cons e S ih =>
    simp only [List.length_cons] at hcount
    obtain ⟨o, ho, hco, hlo, hhi, hnear⟩ :=
      near_rough_one A D e forb hD (hS e List.mem_cons_self) (by omega)
    obtain ⟨O, hlen, hnd, hforb, hzip⟩ :=
      ih (o :: forb) (fun x hx => hS x (List.mem_cons_of_mem _ hx))
        (by simp only [List.length_cons]; omega)
    refine ⟨o :: O, by simp [hlen], ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun h => hforb o h List.mem_cons_self, hnd⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ho
      · exact fun h => hforb x hx (List.mem_cons_of_mem _ h)
    · intro p hp
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hco, hlo, hhi, hnear⟩
      · exact hzip p hp

end PowerProducts
