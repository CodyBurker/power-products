import Mathlib.Tactic

/-!
# Design L: the numerical inequalities of `PROOF.md` (§2, §5, §6)

Only arithmetic: the hypotheses are (some of) the count bounds C1–C5 of `PROOF.md`, which are
not derived
here from the definition of the columns. The bounds `m ≥ 5N/64 - 3` and `F ≤ 9N/512 + 3` are not
needed for I1–I6 (they are used for Lemma 5 and for (K)).
-/

namespace DesignL

/-- I1–I6 of `PROOF.md` §2 from the count bounds C1–C5. -/
theorem ineqs (N m F H T c a : ℤ) (hN : 8192 ≤ N) (hm : m = T + F) (ha : a = m - c)
    (hc1 : 32 * c ≤ N) (hc2 : N < 32 * (c + 1))
    (hm2 : 128 * (m - 4) ≤ 11 * N)
    (hH : 1024 * (H - 3) ≤ 9 * N) (hT : N ≤ 16 * (T + 2)) :
    F ≤ a ∧ 16 * a ≤ N - 32 ∧ 8 * a + 16 * c ≤ N - 20 ∧ 8 * a + 8 * c + 16 * H ≤ N - 60
      ∧ 2 * c + 4 * F + 2 ≤ 4 * a ∧ 8 * a + 32 * H ≤ N - 124 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Chain well-formedness of `PROOF.md` Lemma 2 from I1–I6 and the bounds on σ, τ
(`4σ > N`, `4σ ≤ N + 8`, `2τ ≤ N`, `2τ ≥ N - 2`), with `ε ∈ {0, 1}`. -/
theorem chains (N σ τ a c F H ε : ℤ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hσ1 : N < 4 * σ) (hσ2 : 4 * σ ≤ N + 8) (hτ1 : 2 * τ ≤ N) (hτ2 : N - 2 ≤ 2 * τ)
    (h2 : 16 * a ≤ N - 32) (h3 : 8 * a + 16 * c ≤ N - 20)
    (h4 : 8 * a + 8 * c + 16 * H ≤ N - 60) (h5 : 2 * c + 4 * F + 2 ≤ 4 * a)
    (h6 : 8 * a + 32 * H ≤ N - 124) :
    -- S3, V5, B3, B6, B9/B10
    σ + 2 * a + 2 * ε ≤ τ - 4 * c + 2
      ∧ (2 * σ + 4 * a + 4 * ε + 8 * H) + 4 ≤ 2 * τ - 4 * c
      ∧ τ + 2 * c + 4 * F + 2 ≤ (2 * σ + 4 * a + 4 * ε) - 1
      ∧ (2 * σ + 4 * a + 4 * ε + 8 * H) + 17 ≤ 3 * σ + 2 * a - 4
      ∧ 3 * σ + 4 * a - 2 ≤ N - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- (T) of `PROOF.md` §5: every "rest" item is below the total of the level of C-triples. -/
theorem tierT (N c L : ℤ) (hN : 8192 ≤ N) (hc1 : 32 * c ≤ N) (hc2 : N < 32 * (c + 1))
    (hL : 512 * L ≤ N) : (L - 1) * N ≤ 4 * c * (c - 1) := by
  have hc : 255 ≤ c := by omega
  have h1 : 512 * ((L - 1) * N) ≤ N * N := by nlinarith
  have h2 : N * N ≤ (32 * c + 31) * (32 * c + 31) := by nlinarith
  nlinarith

/-- Lemma 5 of `PROOF.md` §6, the arithmetic core: if `p ≥ 63` and
`87 N < 128 ((p+2)² + 1)`, then `81 N + 16·128 ≤ 128 p²`. -/
theorem psq (N p : ℤ) (hp : 63 ≤ p)
    (h2 : 87 * N < 128 * ((p + 2) * (p + 2) + 1)) : 81 * N + 16 * 128 ≤ 128 * (p * p) := by
  nlinarith

end DesignL

#print axioms DesignL.ineqs
#print axioms DesignL.chains
#print axioms DesignL.tierT
#print axioms DesignL.psq
