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


/-! ## Column-grouped certificates (linear-time checkable) -/

/-- A column: odd part `k` and entries `(i, e, side)`; base `k * 2^i`, exponent `e`. -/
abbrev Col := ℕ × List (ℕ × ℕ × Bool)

def colSide (b : Bool) (c : Col) : List (ℕ × ℕ) :=
  (c.2.filter (fun t => t.2.2 == b)).map fun t => (c.1 * 2 ^ t.1, t.2.1)

def sideList (b : Bool) (cols : List Col) : List (ℕ × ℕ) := cols.flatMap (colSide b)

def eSum (b : Bool) (es : List (ℕ × ℕ × Bool)) : ℕ :=
  ((es.filter (fun t => t.2.2 == b)).map fun t => t.2.1).sum

def iSumCol (b : Bool) (es : List (ℕ × ℕ × Bool)) : ℕ :=
  ((es.filter (fun t => t.2.2 == b)).map fun t => t.1 * t.2.1).sum

def iSum (b : Bool) (cols : List Col) : ℕ := (cols.map fun c => iSumCol b c.2).sum

def colOK (c : Col) : Bool := c.1 == 1 || eSum true c.2 == eSum false c.2

def designOK (cols : List Col) : Bool :=
  cols.all colOK && iSum true cols == iSum false cols

theorem prodPow_colSide (b : Bool) (k : ℕ) (es : List (ℕ × ℕ × Bool)) :
    prodPow (colSide b (k, es)) = k ^ eSum b es * 2 ^ iSumCol b es := by
  induction es with
  | nil => simp [colSide, eSum, iSumCol]
  | cons t es ih =>
      obtain ⟨i, e, c⟩ := t
      by_cases h : c = b
      · subst h
        simp only [colSide, eSum, iSumCol, List.filter_cons, beq_self_eq_true, ite_true,
          List.map_cons, prodPow_cons, List.sum_cons] at ih ⊢
        rw [ih, mul_pow, pow_add, pow_add, ← pow_mul]
        ring
      · have hb : (c == b) = false := by simpa using h
        simp only [colSide, eSum, iSumCol, List.filter_cons, hb] at ih ⊢
        simpa using ih

/-- `prodPow` of one side: (∏ over columns of k^(eSum)) * 2^(iSum). -/
theorem prodPow_sideList (b : Bool) (cols : List Col) :
    prodPow (sideList b cols) = (cols.map fun c => c.1 ^ eSum b c.2).prod * 2 ^ iSum b cols := by
  induction cols with
  | nil => simp [sideList, iSum]
  | cons c cols ih =>
      obtain ⟨k, es⟩ := c
      simp only [sideList, List.flatMap_cons, prodPow_append] at ih ⊢
      rw [ih, prodPow_colSide]
      simp only [List.map_cons, List.prod_cons, iSum, List.sum_cons, pow_add]
      ring

/-- **Certificate theorem**: a column-grouped design that passes the linear check balances. -/
theorem designOK_balanced (cols : List Col) (h : designOK cols = true) :
    prodPow (sideList true cols) = prodPow (sideList false cols) := by
  simp only [designOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hc, h2⟩ := h
  rw [prodPow_sideList, prodPow_sideList, h2]
  congr 1
  congr 1
  apply List.map_congr_left
  intro c hcm
  have := hc c hcm
  simp only [colOK, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h1 | h1
  · rw [h1]; simp
  · rw [h1]

/-! ## Certificates with the extra base `3 * j` (n ≡ 1 mod 4) -/

theorem prod_map_pow_ite (cols : List Col) (m e : ℕ) :
    (cols.map fun c => c.1 ^ (if c.1 = m then e else 0)).prod
      = m ^ (e * (cols.map Prod.fst).count m) := by
  induction cols with
  | nil => simp
  | cons c cols ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.count_cons]
      by_cases h : c.1 = m
      · subst h; simp [mul_add, pow_add, mul_comm]
      · have : (c.1 == m) = false := by simpa using h
        simp [h, this]

/-- ghost exponent that the extra base `3 * j` contributes to the column of `k` -/
def gx (j e k : ℕ) : ℕ := (if k = 3 then e else 0) + (if k = j then e else 0)

/-- linear check with the extra base `3 * j` (exponent `e`) on the `true` side -/
def designOK1 (j e : ℕ) (cols : List Col) : Bool :=
  (cols.map Prod.fst).count 3 == 1 && (cols.map Prod.fst).count j == 1 &&
  cols.all (fun c => c.1 == 1 || eSum true c.2 + gx j e c.1 == eSum false c.2) &&
  iSum true cols == iSum false cols

theorem designOK1_balanced (j e : ℕ) (cols : List Col) (h : designOK1 j e cols = true) :
    prodPow (sideList true cols ++ [(3 * j, e)]) = prodPow (sideList false cols) := by
  simp only [designOK1, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h3, hj⟩, hc⟩, h2⟩ := h
  rw [prodPow_append, prodPow_sideList, prodPow_sideList, h2]
  have hsplit : (cols.map fun c => c.1 ^ (eSum true c.2 + gx j e c.1)).prod
      = (cols.map fun c => c.1 ^ eSum true c.2).prod * (3 * j) ^ e := by
    have : (fun c : Col => c.1 ^ (eSum true c.2 + gx j e c.1)) = fun c =>
        c.1 ^ eSum true c.2 * (c.1 ^ (if c.1 = 3 then e else 0) * c.1 ^ (if c.1 = j then e else 0)) := by
      funext c; simp only [gx, pow_add]
    rw [this, List.prod_map_mul, List.prod_map_mul, prod_map_pow_ite, prod_map_pow_ite, h3, hj]
    simp [mul_pow]
  have hcong : (cols.map fun c => c.1 ^ (eSum true c.2 + gx j e c.1)).prod
      = (cols.map fun c => c.1 ^ eSum false c.2).prod := by
    congr 1
    apply List.map_congr_left
    intro c hcm
    have := hc c hcm
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h1 | h1
    · rw [h1]; simp
    · rw [h1]
  rw [← hcong, hsplit]
  simp
  ring

end PowerProducts.Elegant
