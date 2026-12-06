import PowerProducts.Basic
import PowerProducts.Design
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Universal power-product identities (E3, scratch; not part of the library)

A *GP gadget* is a pair of lists of entries `(a, e)`: position `a` and exponent `e`; the entry
stands for the pair `(x * r ^ a, e)`.

* `prodPow_gpSide`: one side evaluates to `x ^ (Σ e) * r ^ (Σ a e)`.
* `gp_universal_iff` (**classification criterion**): the identity holds for all `x, r` iff the
  exponent sums and the position-weighted sums agree; already the single instance `x = 2, r = 3`
  forces both (`sums_of_eq_at_2_3`).
* The known identities (`gp_ap`, `triple`, `parallelogram`) and the four sign chambers of the
  4-term GP are instances (`chamber_*`).
* `twoGen_design_balanced`: several free classes `k` and two generators `r, q` (bases
  `k * r^i * q^j`): equal exponent sums per class (`k ≠ 1`) and equal weighted sums `Σ i e`,
  `Σ j e` give equal products.
* `twin_octet`: the universal twin gadget of the twin quad design.
* `solution_of_blocks`: a list of balanced blocks whose pairs use `1..2n` once is a solution
  (via `solution_of_items` in `PowerProducts/Design.lean`).
-/

namespace PowerProducts.Identities

open PowerProducts

/-! ## One generator -/

/-- Entries `(a, e)` become pairs `(x * r ^ a, e)`. -/
def gpSide (x r : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.map fun p => (x * r ^ p.1, p.2)

/-- Sum of the exponents. -/
def eSum (L : List (ℕ × ℕ)) : ℕ := (L.map Prod.snd).sum

/-- Position-weighted exponent sum `Σ a e`. -/
def aSum (L : List (ℕ × ℕ)) : ℕ := (L.map fun p => p.1 * p.2).sum

theorem prodPow_gpSide (x r : ℕ) (L : List (ℕ × ℕ)) :
    prodPow (gpSide x r L) = x ^ eSum L * r ^ aSum L := by
  induction L with
  | nil => simp [gpSide, eSum, aSum]
  | cons p L ih =>
      obtain ⟨a, e⟩ := p
      simp only [gpSide, List.map_cons, prodPow_cons, eSum, aSum, List.sum_cons] at ih ⊢
      rw [ih, mul_pow, pow_add, pow_add, ← pow_mul]
      ring

/-- Sufficiency: equal sums give the identity for every `x, r`. -/
theorem gp_universal_of_sums (L R : List (ℕ × ℕ)) (h0 : eSum L = eSum R)
    (h1 : aSum L = aSum R) (x r : ℕ) :
    prodPow (gpSide x r L) = prodPow (gpSide x r R) := by
  rw [prodPow_gpSide, prodPow_gpSide, h0, h1]

/-- `2^a * 3^b` determines `a` and `b`. -/
theorem two_three_inj {a b c d : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have key : ∀ u v : ℕ, (2 ^ u * 3 ^ v).factorization = u • Finsupp.single 2 1 +
      v • Finsupp.single 3 1 := by
    intro u v
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      Nat.factorization_pow,
      Nat.factorization_pow, h2.factorization, h3.factorization]
  have hf := congrArg Nat.factorization h
  rw [key, key] at hf
  have e2 := congrArg (fun f => f 2) hf
  have e3 := congrArg (fun f => f 3) hf
  simp at e2 e3
  exact ⟨e2, e3⟩

/-- Necessity: the single instance `x = 2, r = 3` already forces both sums to agree. -/
theorem sums_of_eq_at_2_3 (L R : List (ℕ × ℕ))
    (h : prodPow (gpSide 2 3 L) = prodPow (gpSide 2 3 R)) :
    eSum L = eSum R ∧ aSum L = aSum R := by
  rw [prodPow_gpSide, prodPow_gpSide] at h
  exact two_three_inj h

/-- **Classification criterion (one generator).** A GP gadget is a universal identity iff
`Σ e` and `Σ a e` agree on the two sides. -/
theorem gp_universal_iff (L R : List (ℕ × ℕ)) :
    (∀ x r : ℕ, prodPow (gpSide x r L) = prodPow (gpSide x r R)) ↔
      (eSum L = eSum R ∧ aSum L = aSum R) :=
  ⟨fun h => sums_of_eq_at_2_3 L R (h 2 3), fun h x r => gp_universal_of_sums L R h.1 h.2 x r⟩

/-! ### Instances: the known identities and the four chambers of the 4-term GP

Positions `0,1,2,3`; signs listed for positions in order (`+` = left side). By the sign theorem
(`classification.md`) the side patterns with a universal identity are exactly those with at least
two sign changes: up to swapping the sides, `(+,−,−,+)`, `(+,−,+,−)`, `(+,+,−,+)`, `(+,−,+,+)`. -/

/-- Chamber `(+,−,−,+)`: the GP–AP gadget, exponents `(t+2d, t+3d, t, t+d)`. -/
theorem chamber_pmmp (x r t d : ℕ) :
    prodPow (gpSide x r [(0, t + 2*d), (3, t + d)]) =
      prodPow (gpSide x r [(1, t + 3*d), (2, t)]) :=
  gp_universal_of_sums _ _ (by simp [eSum]; ring) (by simp [aSum]; ring) x r

/-- Chamber `(+,−,+,−)` (alternating, missing from R6): exponents `(c, 2c+d, c+2d, d)`;
`c = d = 1` is `x (r²x)³ = (rx)³ (r³x)`. -/
theorem chamber_pmpm (x r c d : ℕ) :
    prodPow (gpSide x r [(0, c), (2, c + 2*d)]) =
      prodPow (gpSide x r [(1, 2*c + d), (3, d)]) :=
  gp_universal_of_sums _ _ (by simp [eSum]; ring) (by simp [aSum]; ring) x r

/-- Chamber `(+,+,−,+)`: exponents `(c, d, 3c+2d, 2c+d)`; `c = d = 1`: `x (rx) (r³x)³ = (r²x)⁵`.
(Its mirror image `(+,−,+,+)` is the reversal of the positions.) -/
theorem chamber_ppmp (x r c d : ℕ) :
    prodPow (gpSide x r [(0, c), (1, d), (3, 2*c + d)]) =
      prodPow (gpSide x r [(2, 3*c + 2*d)]) :=
  gp_universal_of_sums _ _ (by simp [eSum]; ring) (by simp [aSum]; ring) x r

/-- The triple identity (R6): positions `0, α, α+β`, exponents `(β e, (α+β) e, α e)`. -/
theorem triple (x r α β e : ℕ) :
    prodPow (gpSide x r [(0, β*e), (α+β, α*e)]) = prodPow (gpSide x r [(α, (α+β)*e)]) :=
  gp_universal_of_sums _ _ (by simp [eSum]; ring) (by simp [aSum]; ring) x r

/-- The 1-dimensional parallelogram (R6): positions `0, p, q, p+q`, exponents
`a + δ·(p, 0, p+q, q)`. -/
theorem parallelogram (x r p q a δ : ℕ) :
    prodPow (gpSide x r [(0, a + p*δ), (p+q, a + q*δ)]) =
      prodPow (gpSide x r [(p, a), (q, a + (p+q)*δ)]) :=
  gp_universal_of_sums _ _ (by simp [eSum]; ring) (by simp [aSum]; ring) x r

/-! ## Several free classes and two generators -/

/-- Exponent sum attached to the class `k` in a list of `(class, exponent)` pairs. -/
def keySum (k : ℕ) (L : List (ℕ × ℕ)) : ℕ := ((L.filter (fun t => t.1 = k)).map Prod.snd).sum

theorem keySum_cons (k a e : ℕ) (L : List (ℕ × ℕ)) :
    keySum k ((a, e) :: L) = (if a = k then e else 0) + keySum k L := by
  unfold keySum
  by_cases h : a = k
  · simp [h]
  · simp [h]

/-- Grouping the powers by class. -/
theorem prod_pow_eq_keys (K : Finset ℕ) :
    ∀ L : List (ℕ × ℕ), (∀ t ∈ L, t.1 ∈ K) →
      (L.map (fun t => t.1 ^ t.2)).prod = ∏ k ∈ K, k ^ keySum k L
  | [], _ => by simp [keySum]
  | (a, e) :: L, h => by
      have ha : a ∈ K := h (a, e) (by simp)
      have ih := prod_pow_eq_keys K L (fun t ht => h t (by simp [ht]))
      simp only [List.map_cons, List.prod_cons, keySum_cons, pow_add, Finset.prod_mul_distrib]
      rw [ih]
      congr 1
      rw [Finset.prod_eq_single a (fun k _ hk => by simp [Ne.symm hk]) (fun h' => absurd ha h')]
      simp

/-- Entries `(k, i, j, e)` become pairs `(k * r^i * q^j, e)`. -/
def side2 (r q : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map fun t => (t.1 * r ^ t.2.1 * q ^ t.2.2.1, t.2.2.2)

/-- The `(class, exponent)` pairs of a list of entries. -/
def classes (L : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ) := L.map fun t => (t.1, t.2.2.2)

def iSum (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := (L.map fun t => t.2.1 * t.2.2.2).sum

def jSum (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := (L.map fun t => t.2.2.1 * t.2.2.2).sum

theorem prodPow_side2 (r q : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) :
    prodPow (side2 r q L) =
      ((classes L).map fun t => t.1 ^ t.2).prod * r ^ iSum L * q ^ jSum L := by
  induction L with
  | nil => simp [side2, classes, iSum, jSum]
  | cons t L ih =>
      obtain ⟨k, i, j, e⟩ := t
      simp only [side2, classes, iSum, jSum, List.map_cons, prodPow_cons, List.prod_cons,
        List.sum_cons] at ih ⊢
      rw [ih, mul_pow, mul_pow, pow_add, pow_add, ← pow_mul, ← pow_mul]
      ring

/-- **Multi-class criterion (two generators).** If every class `k ≠ 1` has equal exponent sums
on both sides and the weighted sums `Σ i e`, `Σ j e` agree, the products agree. The generators
`r, q` are arbitrary (no primality is used). -/
theorem twoGen_design_balanced (r q : ℕ) (Lp Lm : List (ℕ × ℕ × ℕ × ℕ))
    (hk : ∀ k, k ≠ 1 → keySum k (classes Lp) = keySum k (classes Lm))
    (hi : iSum Lp = iSum Lm) (hj : jSum Lp = jSum Lm) :
    prodPow (side2 r q Lp) = prodPow (side2 r q Lm) := by
  rw [prodPow_side2, prodPow_side2, hi, hj]
  congr 2
  set K : Finset ℕ := ((classes Lp ++ classes Lm).map Prod.fst).toFinset
  have hp : ∀ t ∈ classes Lp, t.1 ∈ K := by
    intro t ht
    simp only [K, List.mem_toFinset, List.map_append, List.mem_append, List.mem_map]
    exact Or.inl ⟨t, ht, rfl⟩
  have hm : ∀ t ∈ classes Lm, t.1 ∈ K := by
    intro t ht
    simp only [K, List.mem_toFinset, List.map_append, List.mem_append, List.mem_map]
    exact Or.inr ⟨t, ht, rfl⟩
  rw [prod_pow_eq_keys K _ hp, prod_pow_eq_keys K _ hm]
  apply Finset.prod_congr rfl
  intro k _
  by_cases h1 : k = 1
  · subst h1; simp
  · rw [hk k h1]

/-! ## The twin octet -/

/-- **Twin octet** (universal): two free classes `x, y`, a multiplicative parallelogram
`s₁ s₄ = s₂ s₃`, and four exponent dominoes `(uᵢ, uᵢ + δ)` with `u₁ + u₄ = u₂ + u₃`.
In the twin quad design `x = 6m−1`, `y = 6m+1`, the `sᵢ` are 3-smooth and the dominoes are
`((6m'−1)s, (6m'+1)s)`, `δ = 2s`. -/
theorem twin_octet (x y s₁ s₂ s₃ s₄ u₁ u₂ u₃ u₄ δ : ℕ) (hs : s₁ * s₄ = s₂ * s₃)
    (hu : u₁ + u₄ = u₂ + u₃) :
    prodPow [(x * s₁, u₁), (x * s₄, u₄), (y * s₂, u₂ + δ), (y * s₃, u₃ + δ)] =
      prodPow [(x * s₂, u₂), (x * s₃, u₃), (y * s₁, u₁ + δ), (y * s₄, u₄ + δ)] := by
  have hx : x ^ u₁ * x ^ u₄ = x ^ u₂ * x ^ u₃ := by rw [← pow_add, ← pow_add, hu]
  have hy : y ^ u₁ * y ^ u₄ = y ^ u₂ * y ^ u₃ := by rw [← pow_add, ← pow_add, hu]
  have hsδ : (s₁ * s₄) ^ δ = (s₂ * s₃) ^ δ := by rw [hs]
  calc prodPow [(x * s₁, u₁), (x * s₄, u₄), (y * s₂, u₂ + δ), (y * s₃, u₃ + δ)]
      = (x ^ u₁ * x ^ u₄) * (y ^ u₂ * y ^ u₃) * y ^ δ * y ^ δ *
          (s₁ ^ u₁ * s₄ ^ u₄ * s₂ ^ u₂ * s₃ ^ u₃) * (s₂ * s₃) ^ δ := by
        simp only [prodPow_cons, prodPow_nil, mul_pow, pow_add]; ring
    _ = (x ^ u₂ * x ^ u₃) * (y ^ u₁ * y ^ u₄) * y ^ δ * y ^ δ *
          (s₁ ^ u₁ * s₄ ^ u₄ * s₂ ^ u₂ * s₃ ^ u₃) * (s₁ * s₄) ^ δ := by
        rw [hx, ← hy, hsδ]
    _ = prodPow [(x * s₂, u₂), (x * s₃, u₃), (y * s₁, u₁ + δ), (y * s₄, u₄ + δ)] := by
        simp only [prodPow_cons, prodPow_nil, mul_pow, pow_add]; ring

/-! ## Balanced blocks give a solution -/

/-- A list of balanced blocks `(lhs, rhs)` whose pairs use every number of `1..2n` exactly once
is a solution. Reuses `solution_of_items` (`PowerProducts/Design.lean`) with zero defects. -/
theorem solution_of_blocks (n : ℕ) (blocks : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hb : ∀ b ∈ blocks, prodPow b.1 = prodPow b.2)
    (hperm : isPermOfRange (flattenPairs (blocks.flatMap Prod.fst ++ blocks.flatMap Prod.snd))
      (2 * n) = true) : Nonempty (Solution n) := by
  let items : List Item := blocks.map fun b => ⟨b.1, b.2, V4.zero, V4.zero⟩
  have hv : ∀ i ∈ items, i.Valid := by
    intro i hi
    simp only [items, List.mem_map] at hi
    obtain ⟨b, hbm, rfl⟩ := hi
    simp [Item.Valid, V4.val_zero, hb b hbm]
  have hbal : V4.sum (items.map Item.dl) = V4.sum (items.map Item.dr) := by
    simp [items, Function.comp_def]
  have hl : items.flatMap Item.lhs = blocks.flatMap Prod.fst := by
    simp [items, List.flatMap_map]
  have hr : items.flatMap Item.rhs = blocks.flatMap Prod.snd := by
    simp [items, List.flatMap_map]
  apply solution_of_items n items hv hbal
  rw [hl, hr]
  exact hperm

end PowerProducts.Identities

#print axioms PowerProducts.Identities.gp_universal_iff
#print axioms PowerProducts.Identities.chamber_pmmp
#print axioms PowerProducts.Identities.chamber_pmpm
#print axioms PowerProducts.Identities.chamber_ppmp
#print axioms PowerProducts.Identities.triple
#print axioms PowerProducts.Identities.parallelogram
#print axioms PowerProducts.Identities.twoGen_design_balanced
#print axioms PowerProducts.Identities.twin_octet
#print axioms PowerProducts.Identities.solution_of_blocks
