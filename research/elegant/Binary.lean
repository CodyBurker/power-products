import PowerProducts.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Binary design: scratch formalisation (research/elegant, not part of the library)

* `gp_ap_balanced`: the 4-term GP / 4-term AP gadget.
* `parallelogram_balanced`: 1-dimensional multiplicative parallelogram vs additive one.
* `column_design_balanced`: if every odd part `k` has equal exponent sums on both sides and the
  2-adic weighted sums agree, then the products agree (bases written as `k * 2^i`).
-/

namespace PowerProducts.Elegant

open PowerProducts

/-- x^(t+2d) (r³x)^(t+d) = (rx)^(t+3d) (r²x)^t. -/
theorem gp_ap_balanced (x r t d : ℕ) :
    prodPow [(x, t + 2*d), (r^3 * x, t + d)] = prodPow [(r * x, t + 3*d), (r^2 * x, t)] := by
  simp only [prodPow_cons, prodPow_nil, mul_pow, pow_add, ← pow_mul]
  ring

/-- Multiplicative parallelogram x·r^{0,p,q,p+q} against additive a + δ{p,0,p+q,q}. -/
theorem parallelogram_balanced (x r p q a δ : ℕ) :
    prodPow [(x, a + p*δ), (x * r^(p+q), a + q*δ)] =
      prodPow [(x * r^p, a), (x * r^q, a + (p+q)*δ)] := by
  simp only [prodPow_cons, prodPow_nil, mul_pow, pow_add, ← pow_mul]
  ring

/-- Universal 3-gadget: x^(βe) (x r^(α+β))^(αe) = (x r^α)^((α+β)e). -/
theorem triple_balanced (x r α β e : ℕ) :
    prodPow [(x, β*e), (x * r^(α+β), α*e)] = prodPow [(x * r^α, (α+β)*e)] := by
  simp only [prodPow_cons, prodPow_nil, mul_pow, pow_add, ← pow_mul]
  ring

/-- Sum of the exponents attached to the key `k`. -/
def keySum (k : ℕ) (L : List (ℕ × ℕ)) : ℕ := ((L.filter (fun t => t.1 = k)).map Prod.snd).sum

theorem keySum_nil (k : ℕ) : keySum k [] = 0 := rfl

theorem keySum_cons (k a e : ℕ) (L : List (ℕ × ℕ)) :
    keySum k ((a, e) :: L) = (if a = k then e else 0) + keySum k L := by
  unfold keySum
  by_cases h : a = k
  · simp [h]
  · simp [h]

/-- Grouping: the product of `a^e` over a list equals the product over keys of `k^(keySum k)`. -/
theorem prod_pow_eq_keys (K : Finset ℕ) :
    ∀ L : List (ℕ × ℕ), (∀ t ∈ L, t.1 ∈ K) →
      (L.map (fun t => t.1 ^ t.2)).prod = ∏ k ∈ K, k ^ keySum k L
  | [], _ => by simp [keySum_nil]
  | (a, e) :: L, h => by
      have ha : a ∈ K := h (a, e) (by simp)
      have ih := prod_pow_eq_keys K L (fun t ht => h t (by simp [ht]))
      simp only [List.map_cons, List.prod_cons, keySum_cons, pow_add, Finset.prod_mul_distrib]
      rw [ih]
      congr 1
      rw [Finset.prod_eq_single a (fun k _ hk => by simp [Ne.symm hk]) (fun h' => absurd ha h')]
      simp

/-- Column split: `prodPow` of bases `k * 2^i` = (∏ k^e) * 2^(Σ i e). -/
theorem prodPow_column (L : List (ℕ × ℕ × ℕ)) :
    prodPow (L.map fun t => (t.1 * 2 ^ t.2.1, t.2.2)) =
      ((L.map fun t => (t.1, t.2.2)).map (fun t => t.1 ^ t.2)).prod *
        2 ^ (L.map fun t => t.2.1 * t.2.2).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
      obtain ⟨k, i, e⟩ := t
      simp only [List.map_cons, prodPow_cons, List.prod_cons, List.sum_cons, ih, mul_pow,
        pow_add, ← pow_mul]
      ring

/-- **Binary design lemma.** Bases are written `k * 2^i` (entries `(k, i, e)`). If for every
`k ≠ 1` the exponents attached to `k` have equal sums on both sides, and the 2-adic weighted
sums `Σ i·e` agree, then both sides have the same product. (No primality is used.) -/
theorem column_design_balanced (Lp Lm : List (ℕ × ℕ × ℕ))
    (hk : ∀ k, k ≠ 1 → keySum k (Lp.map fun t => (t.1, t.2.2)) =
      keySum k (Lm.map fun t => (t.1, t.2.2)))
    (h2 : (Lp.map fun t => t.2.1 * t.2.2).sum = (Lm.map fun t => t.2.1 * t.2.2).sum) :
    prodPow (Lp.map fun t => (t.1 * 2 ^ t.2.1, t.2.2)) =
      prodPow (Lm.map fun t => (t.1 * 2 ^ t.2.1, t.2.2)) := by
  rw [prodPow_column, prodPow_column, h2]
  congr 1
  set K : Finset ℕ := ((Lp ++ Lm).map Prod.fst).toFinset
  have hp : ∀ t ∈ Lp.map (fun t => (t.1, t.2.2)), t.1 ∈ K := by
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    simp [K]
    exact Or.inl ⟨u.2.1, u.2.2, hu⟩
  have hm : ∀ t ∈ Lm.map (fun t => (t.1, t.2.2)), t.1 ∈ K := by
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    simp [K]
    exact Or.inr ⟨u.2.1, u.2.2, hu⟩
  rw [prod_pow_eq_keys K _ hp, prod_pow_eq_keys K _ hm]
  apply Finset.prod_congr rfl
  intro k _
  by_cases h1 : k = 1
  · subst h1; simp
  · rw [hk k h1]

/-- The extra base of the n ≡ 1 (mod 4) fix splits: (a*b)^e = a^e * b^e. -/
theorem prodPow_mul_split (a b e : ℕ) : prodPow [(a * b, e)] = prodPow [(a, e), (b, e)] := by
  simp [mul_pow]

end PowerProducts.Elegant
