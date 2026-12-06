import Mathlib.Tactic

/-!
# The split self-similarity of the binary design (research scratch, E4)

Exponent set of the binary design for `N = 2n`: the numbers `x ≤ N` whose odd part exceeds `N/4`,
i.e. the odd `x ∈ (N/4, N]` and the `x = 2y` (`y` odd) with `y ∈ (N/4, N/2]`:
`inE N x :↔ (x odd ∧ N < 4x ∧ x ≤ N) ∨ (x ≡ 2 (mod 4) ∧ N < 2x ≤ 2N)`.

* `split_mem`, `split_surj`, `split_inj`: for `8 ∣ N`, `(x, ±) ↦ 2x ± d(x)` (`d = 1` for odd `x`,
  `2` otherwise) is a bijection `E(N) × {±} → E(2N)`.
* `group_split`: a zero-sum signed group of such numbers splits into two zero-sum halves.
-/

namespace PowerProducts.ElegantInduction

/-- Membership in the binary exponent set `E(N)`. -/
def inE (N x : ℕ) : Prop :=
  (x % 2 = 1 ∧ N < 4 * x ∧ x ≤ N) ∨ (x % 4 = 2 ∧ N < 2 * x ∧ x ≤ N)

/-- Half-width of the split domino of `x`. -/
def dd (x : ℕ) : ℕ := if x % 2 = 1 then 1 else 2

theorem split_mem (N x : ℕ) (h8 : N % 8 = 0) (hx : inE N x) :
    inE (2 * N) (2 * x + dd x) ∧ inE (2 * N) (2 * x - dd x) := by
  unfold inE dd at *
  split_ifs with h <;> omega

theorem split_surj (N z : ℕ) (h8 : N % 8 = 0) (hz : inE (2 * N) z) :
    ∃ x, inE N x ∧ (z = 2 * x + dd x ∨ z = 2 * x - dd x) := by
  unfold inE at hz
  rcases hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- z odd: x is the odd one of (z-1)/2, (z+1)/2
    by_cases hp : ((z - 1) / 2) % 2 = 1
    · refine ⟨(z - 1) / 2, ?_, ?_⟩
      · unfold inE; left; omega
      · left; unfold dd; rw [if_pos hp]; omega
    · refine ⟨(z + 1) / 2, ?_, ?_⟩
      · unfold inE; left; omega
      · right; unfold dd; rw [if_pos (by omega)]; omega
  · -- z = 2w, w odd: x = 2y with y the odd one of (w-1)/2, (w+1)/2
    by_cases hp : ((z / 2 - 1) / 2) % 2 = 1
    · refine ⟨2 * ((z / 2 - 1) / 2), ?_, ?_⟩
      · unfold inE; right; omega
      · left; unfold dd; rw [if_neg (by omega)]; omega
    · refine ⟨2 * ((z / 2 + 1) / 2), ?_, ?_⟩
      · unfold inE; right; omega
      · right; unfold dd; rw [if_neg (by omega)]; omega

theorem split_inj (N x y : ℕ) (hx : inE N x) (hy : inE N y) :
    (2 * x + dd x = 2 * y + dd y → x = y) ∧ (2 * x - dd x = 2 * y - dd y → x = y) ∧
      2 * x + dd x ≠ 2 * y - dd y := by
  unfold inE dd at *
  split_ifs <;> omega

/-! ## Splitting a zero-sum group -/

/-- `d` as an integer. -/
def ddZ (x : ℤ) : ℤ := if x % 2 = 1 then 1 else 2

/-- An even-size index set carries a balanced ±1 labelling. -/
theorem balanced_signs {ι : Type*} [DecidableEq ι] (s : Finset ι) (he : Even s.card) :
    ∃ c : ι → ℤ, (∀ i, c i = 1 ∨ c i = -1) ∧ ∑ i ∈ s, c i = 0 := by
  classical
  induction' h : s.card using Nat.strong_induction_on with m ih generalizing s
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have : m = 0 := by
      rcases he with ⟨k, hk⟩; omega
    subst this
    rw [Finset.card_eq_zero] at h
    subst h
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  · obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb, hab⟩ : ∃ b ∈ s, b ≠ a := by
      by_contra hcon
      push Not at hcon
      have : s ⊆ {a} := fun x hx => by simp [hcon x hx]
      have := Finset.card_le_card this
      simp at this; omega
    set t := (s.erase a).erase b with ht
    have htc : t.card = m - 2 := by
      rw [ht, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, hb⟩),
        Finset.card_erase_of_mem ha, h]; omega
    obtain ⟨c, hc1, hc2⟩ := ih (m - 2) (by omega) t
      (by rw [htc]; rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩) htc
    refine ⟨fun i => if i = a then 1 else if i = b then -1 else c i, ?_, ?_⟩
    · intro i; dsimp only; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact hc1 i
    · rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, hb⟩)]
      rw [if_pos rfl, if_neg hab, if_pos rfl]
      have : ∑ x ∈ t, (if x = a then (1:ℤ) else if x = b then -1 else c x) = ∑ x ∈ t, c x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxa : x ≠ a := fun e => by subst e; simp [ht] at hx
        have hxb : x ≠ b := fun e => by subst e; simp [ht] at hx
        simp [hxa, hxb]
      rw [← ht, this, hc2]; ring

/-- Core combinatorics: values `d i ∈ {1, 2}` with an even number of 1's, and an even number of
2's in case there are no 1's, admit signs `c i = ±1` with `∑ c i d i = 0`. -/
theorem signs_one_two {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℤ)
    (hd : ∀ i, d i = 1 ∨ d i = 2)
    (h1 : Even (Finset.univ.filter (fun i => d i = 1)).card)
    (h2 : (Finset.univ.filter (fun i => d i = 1)).card = 0 →
      Even (Finset.univ.filter (fun i => d i = 2)).card) :
    ∃ c : ι → ℤ, (∀ i, c i = 1 ∨ c i = -1) ∧ ∑ i, c i * d i = 0 := by
  classical
  set A := Finset.univ.filter (fun i => d i = 1) with hA
  set B := Finset.univ.filter (fun i => d i = 2) with hB
  have hsplit : ∀ c : ι → ℤ, ∑ i, c i * d i = ∑ i ∈ A, c i + 2 * ∑ i ∈ B, c i := by
    intro c
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; norm_num at h2
    have hun : A ∪ B = Finset.univ := by
      ext i; simp only [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [hd i]
    rw [← hun, Finset.sum_union hdisj, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i hi; simp [hA] at hi; rw [hi]; ring
    · apply Finset.sum_congr rfl; intro i hi; simp [hB] at hi; rw [hi]; ring
  by_cases hBe : Even B.card
  · obtain ⟨c1, hc1, hs1⟩ := balanced_signs A h1
    obtain ⟨c2, hc2, hs2⟩ := balanced_signs B hBe
    refine ⟨fun i => if d i = 1 then c1 i else c2 i, ?_, ?_⟩
    · intro i; dsimp only; split_ifs; exacts [hc1 i, hc2 i]
    · rw [hsplit]
      have e1 : ∑ i ∈ A, (if d i = 1 then c1 i else c2 i) = ∑ i ∈ A, c1 i :=
        Finset.sum_congr rfl (fun i hi => by simp [hA] at hi; simp [hi])
      have e2 : ∑ i ∈ B, (if d i = 1 then c1 i else c2 i) = ∑ i ∈ B, c2 i :=
        Finset.sum_congr rfl (fun i hi => by simp [hB] at hi; simp [hi])
      rw [e1, e2, hs1, hs2]; ring
  · -- B odd, so A has at least two elements
    have hA2 : 2 ≤ A.card := by
      rcases h1 with ⟨k, hk⟩
      rcases Nat.eq_zero_or_pos A.card with h0 | h0
      · exact absurd (h2 h0) hBe
      · omega
    obtain ⟨b, hb⟩ : B.Nonempty := Finset.card_pos.mp (by
      rcases Nat.eq_zero_or_pos B.card with h0 | h0
      · rw [h0] at hBe; exact absurd ⟨0, rfl⟩ hBe
      · exact h0)
    obtain ⟨a1, ha1⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a2, ha2, ha12⟩ : ∃ a2 ∈ A, a2 ≠ a1 := by
      by_contra hcon; push Not at hcon
      have : A ⊆ {a1} := fun x hx => by simp [hcon x hx]
      have := Finset.card_le_card this; simp at this; omega
    set A' := (A.erase a1).erase a2 with hA'
    set B' := B.erase b with hB'
    have hA'c : A'.card = A.card - 2 := by
      rw [hA', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12, ha2⟩),
        Finset.card_erase_of_mem ha1]; omega
    have hB'c : B'.card = B.card - 1 := by rw [hB', Finset.card_erase_of_mem hb]
    obtain ⟨c1, hc1, hs1⟩ := balanced_signs A' (by
      rw [hA'c]; rcases h1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
    obtain ⟨c2, hc2, hs2⟩ := balanced_signs B' (by
      rw [hB'c]; rcases Nat.even_or_odd B.card with h | ⟨k, hk⟩
      · exact absurd h hBe
      · exact ⟨k, by omega⟩)
    let c : ι → ℤ := fun i => if i = a1 then -1 else if i = a2 then -1 else if i = b then 1
      else if d i = 1 then c1 i else c2 i
    refine ⟨c, ?_, ?_⟩
    · intro i; simp only [c]; split_ifs
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact hc1 i
      · exact hc2 i
    · rw [hsplit]
      have hbA : b ∉ A := by
        intro h; simp [hA] at h; simp [hB] at hb; rw [h] at hb; norm_num at hb
      have hdb : d b = 2 := by simpa [hB] using hb
      have hd1 : d a1 = 1 := by simpa [hA] using ha1
      have hd2 : d a2 = 1 := by simpa [hA] using ha2
      have hba1 : b ≠ a1 := fun e => hbA (e ▸ ha1)
      have hba2 : b ≠ a2 := fun e => hbA (e ▸ ha2)
      have eA : ∑ i ∈ A, c i = -2 + ∑ i ∈ A', c1 i := by
        rw [← Finset.add_sum_erase A _ ha1, ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨ha12, ha2⟩)]
        have : ∑ x ∈ A', c x = ∑ x ∈ A', c1 x := by
          apply Finset.sum_congr rfl; intro x hx
          have hx1 : x ≠ a1 := fun e => by subst e; simp [hA'] at hx
          have hx2 : x ≠ a2 := fun e => by subst e; simp [hA'] at hx
          have hxA : x ∈ A := by simp only [hA', Finset.mem_erase] at hx; exact hx.2.2
          have hxb : x ≠ b := fun e => by subst e; exact hbA hxA
          have hdx : d x = 1 := by simpa [hA] using hxA
          simp [c, hx1, hx2, hxb, hdx]
        rw [← hA', this]; simp [c, ha12]; ring
      have eB : ∑ i ∈ B, c i = 1 + ∑ i ∈ B', c2 i := by
        rw [← Finset.add_sum_erase B _ hb]
        have : ∑ x ∈ B', c x = ∑ x ∈ B', c2 x := by
          apply Finset.sum_congr rfl; intro x hx
          have hxb : x ≠ b := fun e => by subst e; simp [hB'] at hx
          have hxB : x ∈ B := by simp only [hB', Finset.mem_erase] at hx; exact hx.2
          have hdx : d x = 2 := by simpa [hB] using hxB
          have hx1 : x ≠ a1 := fun e => by subst e; rw [hd1] at hdx; norm_num at hdx
          have hx2 : x ≠ a2 := fun e => by subst e; rw [hd2] at hdx; norm_num at hdx
          simp [c, hx1, hx2, hxb, hdx]
        rw [← hB', this]; simp [c, hba1, hba2]
      rw [eA, eB, hs1, hs2]; ring

/-- **Group split.** A zero-sum signed family of numbers that are odd or `≡ 2 (mod 4)` admits
`ε i = ±1` such that both halves `s i (2 x i ± ε i d(x i))` are again zero-sum. -/
theorem group_split {ι : Type*} [Fintype ι] [DecidableEq ι] (s x : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hx : ∀ i, x i % 2 = 1 ∨ x i % 4 = 2)
    (hz : ∑ i, s i * x i = 0) :
    ∃ ε : ι → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∑ i, s i * (2 * x i + ε i * ddZ (x i)) = 0 ∧
      ∑ i, s i * (2 * x i - ε i * ddZ (x i)) = 0 := by
  classical
  set d : ι → ℤ := fun i => ddZ (x i) with hd
  have hd12 : ∀ i, d i = 1 ∨ d i = 2 := by
    intro i; simp only [hd, ddZ]; split_ifs <;> simp
  have hA : ∀ i, d i = 1 ↔ x i % 2 = 1 := by
    intro i; simp only [hd, ddZ]; split_ifs with h <;> simp [h]
  -- parity of the number of odd entries
  have h1 : Even (Finset.univ.filter (fun i => d i = 1)).card := by
    have hz2 := congrArg (fun t : ℤ => (t : ZMod 2)) hz
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hz2
    have hterm : ∀ i, ((s i : ℤ) : ZMod 2) * ((x i : ℤ) : ZMod 2) =
        if d i = 1 then 1 else 0 := by
      intro i
      have hs2 : ((s i : ℤ) : ZMod 2) = 1 := by
        rcases hs i with h | h <;> rw [h] <;> decide
      rw [hs2, one_mul, ← ZMod.intCast_mod (x i) 2, show ((2:ℕ):ℤ) = 2 from rfl]
      by_cases h : d i = 1
      · rw [if_pos h, (hA i).mp h]; simp
      · rw [if_neg h]
        have : x i % 2 = 0 := by
          rcases hx i with h' | h'
          · exact absurd ((hA i).mpr h') h
          · omega
        rw [this]; simp
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_boole] at hz2
    exact ZMod.natCast_eq_zero_iff_even.mp (by simpa using hz2)
  have h2 : (Finset.univ.filter (fun i => d i = 1)).card = 0 →
      Even (Finset.univ.filter (fun i => d i = 2)).card := by
    intro h0
    have hall : ∀ i, x i % 4 = 2 := by
      intro i
      rcases hx i with h' | h'
      · have : i ∈ Finset.univ.filter (fun i => d i = 1) := by
          simp [(hA i).mpr h']
        rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
      · exact h'
    have hd2 : ∀ i, d i = 2 := by
      intro i; rcases hd12 i with h | h
      · have := (hA i).mp h; have := hall i; omega
      · exact h
    have hz4 := congrArg (fun t : ℤ => (t : ZMod 4)) hz
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hz4
    have hterm : ∀ i, ((s i : ℤ) : ZMod 4) * ((x i : ℤ) : ZMod 4) = 2 := by
      intro i
      rw [← ZMod.intCast_mod (x i) 4, show ((4:ℕ):ℤ) = 4 from rfl, hall i]
      rcases hs i with h | h <;> rw [h] <;> decide
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ] at hz4
    have hf : (Finset.univ.filter (fun i => d i = 2)) = Finset.univ := by
      ext i; simp [hd2 i]
    rw [hf, Finset.card_univ]
    have : (4 : ℕ) ∣ Fintype.card ι * 2 := by
      rw [← ZMod.natCast_eq_zero_iff]; simpa [nsmul_eq_mul] using hz4
    rw [Nat.even_iff]; omega
  obtain ⟨c, hc, hsum⟩ := signs_one_two d hd12 h1 h2
  have hss : ∀ i, s i * s i = 1 := by intro i; rcases hs i with h | h <;> rw [h] <;> norm_num
  refine ⟨fun i => s i * c i, ?_, ?_, ?_⟩
  · intro i; dsimp only; rcases hs i with h | h <;> rcases hc i with h' | h' <;> rw [h, h'] <;> norm_num
  · have : ∀ i, s i * (2 * x i + s i * c i * ddZ (x i)) = 2 * (s i * x i) + c i * d i := by
      intro i; have := hss i; simp only [hd]; linear_combination (c i * ddZ (x i)) * this
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.mul_sum, hz,
      hsum]; ring
  · have : ∀ i, s i * (2 * x i - s i * c i * ddZ (x i)) = 2 * (s i * x i) - c i * d i := by
      intro i; have := hss i; simp only [hd]; linear_combination (-(c i * ddZ (x i))) * this
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.mul_sum, hz,
      hsum]; ring

end PowerProducts.ElegantInduction

#print axioms PowerProducts.ElegantInduction.split_surj
#print axioms PowerProducts.ElegantInduction.split_inj
#print axioms PowerProducts.ElegantInduction.split_mem
#print axioms PowerProducts.ElegantInduction.group_split
