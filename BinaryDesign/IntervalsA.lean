import BinaryDesign.Spec

/-!
# Intervals, part A: membership lemmas (agent INTERVALS, sprint 2)

Sufficient conditions, in closed form, for an exponent to lie in a family of atoms, the coins, a
free run, … (`PROOF.md` §3 table). Each lemma takes an explicit index witness. LEAN.
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

theorem mem_gExps {x : ℕ} {gs : List SignedGroup} :
    x ∈ gExps gs ↔ ∃ g ∈ gs, x ∈ g.map Prod.fst := by
  simp [gExps, List.mem_flatMap]

theorem gExps_append (l₁ l₂ : List SignedGroup) : gExps (l₁ ++ l₂) = gExps l₁ ++ gExps l₂ := by
  simp [gExps, List.flatMap_append]

theorem atoms_false_exps (n : ℕ) :
    gExps (atoms n false) = gExps (fives n) ++ gExps (sixes n) ++ gExps (ctrs n) ++
      gExps (triples n) := by
  simp [atoms, gExps_append]

/-- A-triples `F ≤ i < a`: `s_i = σ + 2i`, `b_i = s_i + v_i`, `v_i = 2σ + 4(a − 1 − i)` -/
theorem mem_triples {n x i : ℕ} (h1 : FD n ≤ i) (h2 : i < aD n)
    (hx : x = sig n + 2 * i ∨ x = sig n + 2 * i + (2 * sig n + 4 * (aD n - 1 - i)) ∨
      x = 2 * sig n + 4 * (aD n - 1 - i)) : x ∈ gExps (atoms n false) := by
  rw [atoms_false_exps]
  simp only [List.mem_append]
  right
  rw [mem_gExps]
  refine ⟨_, List.mem_map.2 ⟨i - FD n, List.mem_range.2 (by omega), rfl⟩, ?_⟩
  have e : FD n + (i - FD n) = i := by omega
  rw [e]
  simp only [tri, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- fives `i < F`: `ξ + 4i + 2, ξ + 4i, s_i, s_i + v_i + 2, v_i` -/
theorem mem_fives {n x i : ℕ} (h2 : i < FD n)
    (hx : x = xi n + 4 * i + 2 ∨ x = xi n + 4 * i ∨ x = sig n + 2 * i ∨
      x = sig n + 2 * i + (2 * sig n + 4 * (aD n - 1 - i)) + 2 ∨
      x = 2 * sig n + 4 * (aD n - 1 - i)) : x ∈ gExps (atoms n false) := by
  rw [atoms_false_exps]
  simp only [List.mem_append]
  left; left; left
  rw [mem_gExps]
  refine ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 h2, rfl⟩, ?_⟩
  simp only [five, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- sixes `j < H`, `y = x₀ − 1 + 8j`: `y, y+1, y+2, y+4, y+5, y+6` -/
theorem mem_sixes {n x j : ℕ} (h2 : j < HD n)
    (hx : x = x0 n - 1 + 8 * j ∨ x = x0 n - 1 + 8 * j + 1 ∨ x = x0 n - 1 + 8 * j + 2 ∨
      x = x0 n - 1 + 8 * j + 4 ∨ x = x0 n - 1 + 8 * j + 5 ∨ x = x0 n - 1 + 8 * j + 6) :
    x ∈ gExps (atoms n false) := by
  rw [atoms_false_exps]
  simp only [List.mem_append]
  left; left; right
  rw [mem_gExps]
  refine ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 h2, rfl⟩, ?_⟩
  simp only [six, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- C-triples `j < c`: `s'_j = v'_j − b'_j`, `v'_j = 2τ − 4(c − 1 − j)`, `b'_j = τ + 2 + 2j` -/
theorem mem_ctrs {n x j : ℕ} (h2 : j < cD n)
    (hx : x = (2 * tau n - 4 * (cD n - 1 - j)) - (tau n + 2 + 2 * j) ∨
      x = 2 * tau n - 4 * (cD n - 1 - j) ∨ x = tau n + 2 + 2 * j) :
    x ∈ gExps (atoms n false) := by
  rw [atoms_false_exps]
  simp only [List.mem_append]
  left; right
  rw [mem_gExps]
  refine ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 h2, rfl⟩, ?_⟩
  simp only [ctr, cS, cV, cB, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false]
  omega

/-- the three coins: `x₁ − 1, x₁, x₁ + 1, x₁ + 3, x₁ + 4, x₁ + 5, x₁ + 7, x₁ + 9, x₁ + 11,
x₁ + 13, x₁ + 15, x₁ + 17` -/
theorem mem_coins {n x : ℕ}
    (hx : x + 1 = x1 n ∨ x = x1 n ∨ x = x1 n + 1 ∨ x = x1 n + 3 ∨ x = x1 n + 4 ∨
      x = x1 n + 5 ∨ x = x1 n + 7 ∨ x = x1 n + 9 ∨ x = x1 n + 11 ∨ x = x1 n + 13 ∨
      x = x1 n + 15 ∨ x = x1 n + 17) : x ∈ gExps (coins n) := by
  have h : 1 ≤ x1 n := by unfold x1 x0 sig; omega
  simp only [gExps, coins, loose, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  omega

/-- a run of the list `runs n` (generic) -/
theorem mem_runs_of {n x lo hi d : ℕ} (hr : (lo, hi, d) ∈ runs n) (h1 : lo ≤ x) (h2 : x ≤ hi)
    (h3 : (x - lo) % d = 0) : ∃ r ∈ runs n, InRun r x := ⟨_, hr, h1, h2, h3⟩

theorem R1_mem (n : ℕ) : (sig n + 2 * aD n + 2 * gad n, tau n - 4 * cD n, 2) ∈ runs n := by
  unfold runs; split_ifs <;> simp
theorem R2_mem (n : ℕ) : (tau n - 2 * cD n + 2, tau n, 2) ∈ runs n := by
  unfold runs; split_ifs <;> simp
theorem U_mem (n : ℕ) : (3 * sig n + 4 * aD n, 2 * n - 1, 2) ∈ runs n := by
  unfold runs; split_ifs <;> simp
theorem W_mem (n : ℕ) : (x1 n + 8, 2 * tau n - 4 * cD n, 4) ∈ runs n := by
  unfold runs; split_ifs <;> simp
theorem M2_mem (n : ℕ) : (x1 n + 19, 3 * sig n + 2 * aD n - 4, 2) ∈ runs n := by
  unfold runs; split_ifs <;> simp
theorem M1_mem (n : ℕ) (h : n % 4 ≠ 1) : (xi n + 4 * FD n, x0 n - 3, 2) ∈ runs n := by
  simp [runs, h]
theorem M1a_mem (n : ℕ) (h : n % 4 = 1) : (xi n + 4 * FD n, pD n * pD n - 2, 2) ∈ runs n := by
  simp [runs, h]
theorem M1b_mem (n : ℕ) (h : n % 4 = 1) : (pD n * pD n + 2, x0 n - 3, 2) ∈ runs n := by
  simp [runs, h]

/-! ## Interval lemmas: a whole line of a chain lies in one family -/

theorem sig_odd (n : ℕ) : sig n % 2 = 1 := by unfold sig; omega
theorem tau_odd (n : ℕ) (hn : 1 ≤ n) : tau n % 2 = 1 := by unfold tau; omega
theorem x0_mod (n : ℕ) : x0 n % 4 = 2 := by have := sig_odd n; unfold x0; omega
theorem x1_mod (n : ℕ) : x1 n % 4 = 2 := by have := x0_mod n; unfold x1; omega

/-- S1: the `s_i`, `i < a` (fives for `i < F`, A-triples otherwise) -/
theorem line_S1 {n x : ℕ} (h1 : sig n ≤ x) (h2 : x + 2 ≤ sig n + 2 * aD n) (hx : x % 2 = 1) :
    x ∈ gExps (atoms n false) := by
  have := sig_odd n
  by_cases hF : (x - sig n) / 2 < FD n
  · exact mem_fives (i := (x - sig n) / 2) hF (Or.inr (Or.inr (Or.inl (by omega))))
  · exact mem_triples (i := (x - sig n) / 2) (by omega) (by omega) (Or.inl (by omega))

/-- V1: the `v_i`, `i < a` -/
theorem line_V1 {n x : ℕ} (h1 : 2 * sig n ≤ x) (h2 : x + 4 ≤ 2 * sig n + 4 * aD n)
    (hx : x % 4 = 2) : x ∈ gExps (atoms n false) := by
  have := sig_odd n
  by_cases hF : aD n - 1 - (x - 2 * sig n) / 4 < FD n
  · exact mem_fives (i := aD n - 1 - (x - 2 * sig n) / 4) hF
      (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · exact mem_triples (i := aD n - 1 - (x - 2 * sig n) / 4) (by omega) (by omega)
      (Or.inr (Or.inr (by omega)))

/-- B7: the `b_i`, `F ≤ i < a` -/
theorem line_B7 {n x : ℕ} (h1 : 3 * sig n + 2 * aD n ≤ x + 2)
    (h2 : x + 2 * FD n + 4 ≤ 3 * sig n + 4 * aD n) (hx : x % 2 = 1) :
    x ∈ gExps (atoms n false) := by
  have := sig_odd n
  exact mem_triples (i := (3 * sig n + 4 * aD n - 4 - x) / 2) (by omega) (by omega)
    (Or.inr (Or.inl (by omega)))

/-- B9: the `b_i + 2`, `i < F` -/
theorem line_B9 {n x : ℕ} (h1 : 3 * sig n + 4 * aD n ≤ x + 2 * FD n)
    (h2 : x + 2 ≤ 3 * sig n + 4 * aD n) (hx : x % 2 = 1) (hFa : FD n ≤ aD n) :
    x ∈ gExps (atoms n false) := by
  have := sig_odd n
  exact mem_fives (i := (3 * sig n + 4 * aD n - 2 - x) / 2) (by omega)
    (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

/-- B2: the five dominoes `ξ_i, ξ_i + 2` -/
theorem line_B2 {n x : ℕ} (hn : 1 ≤ n) (h1 : xi n ≤ x) (h2 : x < xi n + 4 * FD n)
    (hx : x % 2 = 1) : x ∈ gExps (atoms n false) := by
  have := tau_odd n hn
  have e : xi n = tau n + 2 * cD n + 2 := rfl
  by_cases h4 : (x - xi n) % 4 = 0
  · exact mem_fives (i := (x - xi n) / 4) (by omega) (Or.inr (Or.inl (by omega)))
  · exact mem_fives (i := (x - xi n) / 4) (by omega) (Or.inl (by omega))

/-- S4: the `s'_j` -/
theorem line_S4 {n x : ℕ} (hn : 1 ≤ n) (h0 : 4 * cD n ≤ tau n) (h1 : tau n + 2 ≤ x + 4 * cD n)
    (h2 : x + 2 * cD n ≤ tau n) (hx : x % 2 = 1) : x ∈ gExps (atoms n false) := by
  have := tau_odd n hn
  exact mem_ctrs (j := (x + 4 * cD n - tau n - 2) / 2) (by omega) (Or.inl (by omega))

/-- B1: the `b'_j` -/
theorem line_B1 {n x : ℕ} (hn : 1 ≤ n) (h1 : tau n + 2 ≤ x) (h2 : x ≤ tau n + 2 * cD n)
    (hx : x % 2 = 1) : x ∈ gExps (atoms n false) := by
  have := tau_odd n hn
  exact mem_ctrs (j := (x - tau n - 2) / 2) (by omega) (Or.inr (Or.inr (by omega)))

/-- V6: the `v'_j` -/
theorem line_V6 {n x : ℕ} (hn : 1 ≤ n) (h0 : 4 * cD n ≤ 2 * tau n)
    (h1 : 2 * tau n + 4 ≤ x + 4 * cD n) (h2 : x ≤ 2 * tau n) (hx : x % 4 = 2) :
    x ∈ gExps (atoms n false) := by
  have := tau_odd n hn
  exact mem_ctrs (j := cD n - 1 - (2 * tau n - x) / 4) (by omega) (Or.inr (Or.inl (by omega)))

/-- B4: the odd elements of the sixes -/
theorem line_B4 {n x : ℕ} (h1 : x0 n ≤ x + 1) (h2 : x + 3 ≤ x1 n) (hx : x % 2 = 1) :
    x ∈ gExps (atoms n false) := by
  have := x0_mod n
  have e : x1 n = x0 n + 8 * HD n := rfl
  have hj : (x + 1 - x0 n) / 8 < HD n := by omega
  rcases (by omega : (x + 1 - x0 n) % 8 = 0 ∨ (x + 1 - x0 n) % 8 = 2 ∨
      (x + 1 - x0 n) % 8 = 4 ∨ (x + 1 - x0 n) % 8 = 6) with h | h | h | h
  · exact mem_sixes hj (Or.inl (by omega))
  · exact mem_sixes hj (Or.inr (Or.inr (Or.inl (by omega))))
  · exact mem_sixes hj (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact mem_sixes hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

/-- V3: the `V` elements of the sixes -/
theorem line_V3 {n x : ℕ} (h1 : x0 n ≤ x) (h2 : x + 4 ≤ x1 n) (hx : x % 4 = 2) :
    x ∈ gExps (atoms n false) := by
  have := x0_mod n
  have e : x1 n = x0 n + 8 * HD n := rfl
  have hj : (x - x0 n) / 8 < HD n := by omega
  rcases (by omega : (x - x0 n) % 8 = 0 ∨ (x - x0 n) % 8 = 4) with h | h
  · exact mem_sixes hj (Or.inr (Or.inl (by omega)))
  · exact mem_sixes hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))

/-- B5: the ten odd coin elements -/
theorem line_B5 {n x : ℕ} (h1 : x1 n ≤ x + 1) (h2 : x ≤ x1 n + 17) (hx : x % 2 = 1) :
    x ∈ gExps (coins n) := by
  have := x1_mod n
  exact mem_coins (by omega)

/-- V4: coin 1's `x₁, x₁ + 4` -/
theorem line_V4 {n x : ℕ} (h1 : x1 n ≤ x) (h2 : x ≤ x1 n + 4) (hx : x % 4 = 2) :
    x ∈ gExps (coins n) := by
  have := x1_mod n
  exact mem_coins (by omega)

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.line_S1
#print axioms PowerProducts.DesignL.line_B4
#print axioms PowerProducts.DesignL.line_B5
