import BinaryDesign.IntervalsA

/-!
# Intervals (`PROOF.md` Lemma 2): `IntervalsSpec n` for `n ≥ 4096` (agent INTERVALS, sprint 2)

Every exponent lies in an atom, a coin, a free run, or is the hole, the junk `1` (`n ≡ 2 mod 4`)
or a gadget exponent (`n ≡ 1 mod 4`). The proof walks the three chains S, V, B of Lemma 2, using
the membership lemmas of `IntervalsA.lean` with explicit index witnesses. LEAN.
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- the arithmetic facts used by the chain walk, in `DesignL`'s vocabulary -/
theorem intervals_facts {n : ℕ} (hn : 4096 ≤ n) :
    (2 * n < 4 * sig n ∧ 4 * sig n ≤ 2 * n + 8 ∧ 2 * tau n ≤ 2 * n ∧ 2 * n ≤ 2 * tau n + 2 ∧
      sig n % 2 = 1 ∧ tau n % 2 = 1) ∧
    32 * cD n ≤ 2 * n ∧ 2 * n < 32 * cD n + 32 ∧
    x0 n = 2 * sig n + 4 * aD n + 4 * gad n ∧ x1 n = x0 n + 8 * HD n ∧
    xi n = tau n + 2 * cD n + 2 ∧ hole n = 3 * sig n + 4 * aD n - 2 * FD n - 2 ∧
    eD n = sig n + 2 * aD n ∧
    ((n % 4 = 1 ∧ gad n = 1) ∨ (n % 4 ≠ 1 ∧ gad n = 0)) ∧
    FD n ≤ aD n ∧ 16 * aD n + 32 ≤ 2 * n ∧ 8 * aD n + 16 * cD n + 20 ≤ 2 * n ∧
    8 * aD n + 8 * cD n + 16 * HD n + 60 ≤ 2 * n ∧ 2 * cD n + 4 * FD n + 2 ≤ 4 * aD n ∧
    8 * aD n + 32 * HD n + 124 ≤ 2 * n ∧
    (n % 4 = 1 → (pD n * pD n) % 2 = 1 ∧ tau n + 2 * cD n + 4 * FD n + 2 < pD n * pD n ∧
      pD n * pD n + 3 < x0 n) := by
  have hI : cD n ≤ mD n ∧ FD n ≤ aD n ∧ 16 * aD n + 32 ≤ 2 * n ∧
      8 * aD n + 16 * cD n + 20 ≤ 2 * n ∧ 8 * aD n + 8 * cD n + 16 * HD n + 60 ≤ 2 * n ∧
      2 * cD n + 4 * FD n + 2 ≤ 4 * aD n ∧ 8 * aD n + 32 * HD n + 124 ≤ 2 * n :=
    BinaryDemand.designL_ineqs_D hn
  have hP : pD n % 2 = 1 ∧ 73 ≤ pD n ∧ 4 * pD n ≤ 2 * n ∧
      81 * (2 * n) + 16 * 128 ≤ 128 * (pD n * pD n) ∧ 128 * (pD n * pD n) ≤ 87 * (2 * n) ∧
      tau n + 2 * cD n + 4 * FD n + 2 < pD n * pD n ∧ pD n * pD n + 3 < x0 n :=
    BinaryDemand.designL_psq hn
  have hst : 2 * n < 4 * sig n ∧ 4 * sig n ≤ 2 * n + 8 ∧ 2 * tau n ≤ 2 * n ∧
      2 * n ≤ 2 * tau n + 2 ∧ sig n % 2 = 1 ∧ tau n % 2 = 1 :=
    BinaryDemand.sig_tau_bounds n (by omega)
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := hI
  obtain ⟨hp, -, -, -, -, hp1, hp2⟩ := hP
  refine ⟨hst, by unfold cD; omega, by unfold cD; omega, rfl, rfl, rfl, rfl, rfl, ?_, h1, h2, h3,
    h4, h5, h6, fun _ => ⟨?_, hp1, hp2⟩⟩
  · unfold gad; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · rw [Nat.mul_mod, hp]

theorem designL_intervals (n : ℕ) (hn : 4096 ≤ n) : IntervalsSpec n := by
  intro x hx
  obtain ⟨hx1, hx2, hres, hnp⟩ := hx
  obtain ⟨⟨s1, s2, t1, t2, so, tod⟩, c1, c2, ex0, ex1, exi, eh, ee, hg, i1, i2, i3, i4, i5, i6,
    hP⟩ := intervals_facts hn
  have hn1 : 1 ≤ n := by omega
  rcases hres with ⟨hodd, hlt⟩ | ⟨hv, hlt⟩ | ⟨h2, rfl⟩
  · -- odd exponents: chains S and B
    by_cases hS : x ≤ tau n
    · -- chain S
      by_cases hA : x + 2 ≤ sig n + 2 * aD n
      · exact Or.inl (line_S1 (by omega) hA hodd)
      by_cases hE : x = sig n + 2 * aD n ∧ n % 4 = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hE.2, Or.inl (by omega)⟩))))
      by_cases hR1 : x ≤ tau n - 4 * cD n
      · exact Or.inr (Or.inr (Or.inl (mem_runs_of (R1_mem n) (by omega) hR1 (by omega))))
      by_cases hC : x + 2 * cD n ≤ tau n
      · exact Or.inl (line_S4 hn1 (by omega) (by omega) hC hodd)
      · exact Or.inr (Or.inr (Or.inl (mem_runs_of (R2_mem n) (by omega) hS (by omega))))
    · -- chain B
      by_cases hC : x ≤ tau n + 2 * cD n
      · exact Or.inl (line_B1 hn1 (by omega) hC hodd)
      by_cases hF : x < xi n + 4 * FD n
      · exact Or.inl (line_B2 hn1 (by omega) hF hodd)
      by_cases hM : x + 3 ≤ x0 n
      · by_cases h1 : n % 4 = 1
        · obtain ⟨hpo, hpl, hph⟩ := hP h1
          by_cases hlo : x < pD n * pD n
          · exact Or.inr (Or.inr (Or.inl (mem_runs_of (M1a_mem n h1) (by omega) (by omega)
              (by omega))))
          · have hne : x ≠ pD n * pD n := fun h => hnp ⟨h1, h⟩
            exact Or.inr (Or.inr (Or.inl (mem_runs_of (M1b_mem n h1) (by omega) (by omega)
              (by omega))))
        · exact Or.inr (Or.inr (Or.inl (mem_runs_of (M1_mem n h1) (by omega) (by omega)
            (by omega))))
      by_cases hX : x + 3 ≤ x1 n
      · exact Or.inl (line_B4 (by omega) hX hodd)
      by_cases hK : x ≤ x1 n + 17
      · exact Or.inr (Or.inl (line_B5 (by omega) hK hodd))
      by_cases hM2 : x + 4 ≤ 3 * sig n + 2 * aD n
      · exact Or.inr (Or.inr (Or.inl (mem_runs_of (M2_mem n) (by omega) (by omega) (by omega))))
      by_cases hT : x + 2 * FD n + 4 ≤ 3 * sig n + 4 * aD n
      · exact Or.inl (line_B7 (by omega) hT hodd)
      by_cases hH : x + 2 * FD n + 2 = 3 * sig n + 4 * aD n
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      by_cases hF2 : x + 2 ≤ 3 * sig n + 4 * aD n
      · exact Or.inl (line_B9 (by omega) hF2 hodd i1)
      · exact Or.inr (Or.inr (Or.inl (mem_runs_of (U_mem n) (by omega) (by omega) (by omega))))
  · -- chain V
    by_cases hA : x + 4 ≤ 2 * sig n + 4 * aD n
    · exact Or.inl (line_V1 (by omega) hA hv)
    by_cases hE : x = 2 * sig n + 4 * aD n ∧ n % 4 = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hE.2, Or.inr (by omega)⟩))))
    by_cases hX : x + 4 ≤ x1 n
    · exact Or.inl (line_V3 (by omega) hX hv)
    by_cases hK : x ≤ x1 n + 4
    · exact Or.inr (Or.inl (line_V4 (by omega) hK hv))
    by_cases hW : x ≤ 2 * tau n - 4 * cD n
    · exact Or.inr (Or.inr (Or.inl (mem_runs_of (W_mem n) (by omega) hW (by omega))))
    · exact Or.inl (line_V6 hn1 (by omega) (by omega) (by omega) hv)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))))

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_intervals
