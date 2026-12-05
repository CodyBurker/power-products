import PowerProducts.Complete

/-!
# Position-wise signs for coefficient lists

`PowerProducts.Complete` gives signs as a `Sublist`, which loses the identity of equal
coefficients. Here a sign is attached to each position of a coefficient list, in the list's own
order: `sgnSum s l` is the signed sum, and signs can be transported along permutations, so
Lemma C (`complete_of_blocks`) can be applied to an unsorted list.
-/

namespace PowerProducts

/-- Signed sum: sign `true` is `+`, `false` is `−`; extra signs or coefficients are ignored. -/
def sgnSum : List Bool → List ℕ → ℤ
  | b :: bs, c :: cs => (if b then (c : ℤ) else -(c : ℤ)) + sgnSum bs cs
  | _, _ => 0

@[simp] theorem sgnSum_cons_cons (b : Bool) (bs : List Bool) (c : ℕ) (cs : List ℕ) :
    sgnSum (b :: bs) (c :: cs) = (if b then (c : ℤ) else -(c : ℤ)) + sgnSum bs cs := rfl

@[simp] theorem sgnSum_nil_left (l : List ℕ) : sgnSum [] l = 0 := rfl

@[simp] theorem sgnSum_nil_right (s : List Bool) : sgnSum s [] = 0 := by
  cases s <;> rfl

theorem Complete.exists_signs {l : List ℕ} (h : Complete l) (t : ℤ) (ht : |t| ≤ (l.sum : ℤ))
    (hpar : t ≡ (l.sum : ℤ) [ZMOD 2]) : ∃ s : List Bool, s.length = l.length ∧ sgnSum s l = t := by
  induction l generalizing t with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    have := abs_nonneg t
    simp only [List.sum_nil, Nat.cast_zero] at ht
    simp [abs_nonpos_iff.1 ht]
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := h
    simp only [List.sum_cons, Nat.cast_add] at ht hpar
    rw [abs_le] at ht
    unfold Int.ModEq at hpar
    have hl0 : (0 : ℤ) ≤ l.sum := by positivity
    by_cases htp : 0 < t
    · obtain ⟨s, hs, hsum⟩ := ih hl (t - c)
        (by rw [abs_le]; constructor <;> omega) (by unfold Int.ModEq; omega)
      exact ⟨true :: s, by simp [hs], by simp [hsum]⟩
    · obtain ⟨s, hs, hsum⟩ := ih hl (t + c)
        (by rw [abs_le]; constructor <;> omega) (by unfold Int.ModEq; omega)
      exact ⟨false :: s, by simp [hs], by simp [hsum]⟩

/-- Strong form of transport: every signing of `l'` has a signing of `l` with the same value. -/
theorem sgnSum_perm {l l' : List ℕ} (hp : l.Perm l') :
    ∀ s' : List Bool, s'.length = l'.length →
      ∃ s : List Bool, s.length = l.length ∧ sgnSum s l = sgnSum s' l' := by
  induction hp with
  | nil => intro s' _; exact ⟨[], rfl, by simp⟩
  | cons x _ ih =>
    intro s' hs'
    match s', hs' with
    | b :: r, hr =>
      obtain ⟨s, hs, hsum⟩ := ih r (by simpa using hr)
      exact ⟨b :: s, by simp [hs], by simp [hsum]⟩
  | swap x y l =>
    intro s' hs'
    match s', hs' with
    | a :: b :: r, hr =>
      refine ⟨b :: a :: r, by simpa using hr, ?_⟩
      simp only [sgnSum_cons_cons]
      ring
  | trans _ _ ih₁ ih₂ =>
    intro s' hs'
    obtain ⟨s₂, hs₂, hsum₂⟩ := ih₂ s' hs'
    obtain ⟨s₁, hs₁, hsum₁⟩ := ih₁ s₂ hs₂
    exact ⟨s₁, hs₁, hsum₁.trans hsum₂⟩

/-- Signs can be transported along a permutation of the coefficients. -/
theorem exists_signs_perm {l l' : List ℕ} (hp : l.Perm l') (t : ℤ)
    (h' : ∃ s : List Bool, s.length = l'.length ∧ sgnSum s l' = t) :
    ∃ s : List Bool, s.length = l.length ∧ sgnSum s l = t := by
  obtain ⟨s', hs', hsum'⟩ := h'
  obtain ⟨s, hs, hsum⟩ := sgnSum_perm hp s' hs'
  exact ⟨s, hs, hsum.trans hsum'⟩

/-- Lemma C, order-free form used by the absorber of `research/asymptotic_proof.md` §4. -/
theorem exists_signs_of_blocks (P : ℕ) (l : List ℕ) (h1 : 1 ∈ l)
    (hblocks : P ≤ (l.filter (fun x => x = 1 ∨ x = 2)).length)
    (hsmall : ∀ x ∈ l, x ≤ (l.filter (fun x => x ≤ P)).sum + 1) (t : ℤ)
    (ht : |t| ≤ (l.sum : ℤ)) (hpar : t ≡ (l.sum : ℤ) [ZMOD 2]) :
    ∃ s : List Bool, s.length = l.length ∧ sgnSum s l = t := by
  set L := l.mergeSort (fun a b => decide (a ≥ b)) with hL
  have hperm : L.Perm l := List.mergeSort_perm l _
  have hsorted : L.Pairwise (· ≥ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
      (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
      (fun a b => by simp; omega) l
    simpa using this
  have hsum : L.sum = l.sum := hperm.sum_eq
  have hC : Complete L := by
    refine complete_of_blocks P hsorted (hperm.mem_iff.2 h1) ?_ ?_
    · rwa [(hperm.filter _).length_eq]
    · intro x hx
      rw [(hperm.filter _).sum_eq]
      exact hsmall x (hperm.mem_iff.1 hx)
  exact exists_signs_perm hperm.symm t (hC.exists_signs t (by rwa [hsum]) (by rwa [hsum]))

/-- Concatenation. -/
theorem sgnSum_append (s₁ s₂ : List Bool) (l₁ l₂ : List ℕ) (h : s₁.length = l₁.length) :
    sgnSum (s₁ ++ s₂) (l₁ ++ l₂) = sgnSum s₁ l₁ + sgnSum s₂ l₂ := by
  induction s₁ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => simp
    | cons _ _ => simp at h
  | cons b bs ih =>
    cases l₁ with
    | nil => simp at h
    | cons c cs =>
      simp only [List.cons_append, sgnSum_cons_cons]
      rw [ih cs (by simpa using h)]
      ring

end PowerProducts
