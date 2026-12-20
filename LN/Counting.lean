import LN.Inventory

/-!
# Counting facts in closed form (agent LN)

* `card_frameExps`: `#exponents(N) = ((N+1)/2 − (N/4+1)/2) + ((N+2)/4 − (N/2+2)/4)`
  (odd numbers in `(N/4, N]` plus numbers `≡ 2 mod 4` in `(N/2, N]`); `card_frameBases'`:
  `#bases = N − #exponents`. With these, the board count `hcount` of `solution_of_inventory` is
  `omega` arithmetic in `n` for each residue class.
* `height_eq_iff`: `height N k = L + 1 ↔ k·2^L ≤ N < k·2^(L+1)`.
* `card_height`: for `L ≥ 2`, the number of columns of height `L + 1` is the number of odd
  integers in `(N/2^(L+1), N/2^L]`, i.e. `(N/2^L + 1)/2 − (N/2^(L+1) + 1)/2`.
* `card_bases_mod4`: #bases(2n) = n, n − 1, n + 1, n for `n ≡ 0, 1, 2, 3 (mod 4)`.
* `card_height_approx`: that number is `N/2^(L+2)` or `N/2^(L+2) + 1`.
* `classCount_eq_sum`: a class count (`height ≡ r mod 4`) is the sum of these over the heights.
-/

namespace PowerProducts.TileFrame

open PowerProducts

/-- the odd numbers in `(a, b]` among `1..M`: `(min M b + 1)/2 − (a+1)/2` -/
theorem card_odd_interval (a b : ℕ) : ∀ M : ℕ,
    ((List.range' 1 M).filter (fun x => decide (x % 2 = 1 ∧ a < x ∧ x ≤ b))).length =
      (min M b + 1) / 2 - (a + 1) / 2
  | 0 => by simp
  | M + 1 => by
      have ih := card_odd_interval a b M
      rw [List.range'_concat, List.filter_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      split <;> simp_all <;> omega

theorem card_exps_aux (N : ℕ) : ∀ M : ℕ,
    ((List.range' 1 M).filter (fun x => !isBase N x)).length =
      ((M + 1) / 2 - (N / 4 + 1) / 2) + ((M + 2) / 4 - (N / 2 + 2) / 4)
  | 0 => by simp
  | M + 1 => by
      have ih := card_exps_aux N M
      rw [List.range'_concat, List.filter_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil, isBase]
      split <;> simp_all <;> omega

/-- **Number of exponents.** -/
theorem card_frameExps (N : ℕ) : (frameExps N).length =
    ((N + 1) / 2 - (N / 4 + 1) / 2) + ((N + 2) / 4 - (N / 2 + 2) / 4) :=
  card_exps_aux N N

/-- **Number of bases.** -/
theorem card_frameBases' (N : ℕ) : (frameBases N).length + (frameExps N).length = N := by
  have := (bases_exps_perm N).length_eq
  simpa using this

theorem height_eq_iff {N k L : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    height N k = L + 1 ↔ k * 2 ^ L ≤ N ∧ N < k * 2 ^ (L + 1) := by
  have h1 := lt_height (i := L) hk hkN
  have h2 := lt_height (i := L + 1) hk hkN
  constructor
  · intro h; rw [h] at h1 h2; exact ⟨h1.1 (by omega), by by_contra hc; have := h2.2 (by omega); omega⟩
  · rintro ⟨ha, hb⟩
    have := h1.2 ha
    have : ¬ (L + 1 < height N k) := fun h => by have := h2.1 h; omega
    omega

/-- **Columns of a given height.** For `L ≥ 2`, the columns of height `L + 1` are the odd
`k ∈ (N/2^(L+1), N/2^L]`. -/
theorem card_height (N L : ℕ) (hL : 2 ≤ L) :
    ((oddCols N).filter (fun k => height N k = L + 1)).length =
      (N / 2 ^ L + 1) / 2 - (N / 2 ^ (L + 1) + 1) / 2 := by
  have h4 : 4 ≤ 2 ^ L := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have hmin : min (N / 4) (N / 2 ^ L) = N / 2 ^ L :=
    min_eq_right (Nat.div_le_div_left h4 (by norm_num))
  rw [← hmin, ← card_odd_interval (N / 2 ^ (L + 1)) (N / 2 ^ L) (N / 4), oddCols, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x hx
  rw [List.mem_range'_1] at hx
  have hxN : x ≤ N := by omega
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [height_eq_iff (by omega) hxN, Nat.le_div_iff_mul_le (by positivity),
    Nat.div_lt_iff_lt_mul (by positivity)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h2, h1⟩
  · rintro ⟨h3, h2, h1⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- Splitting a count by the value of a bounded function. -/
theorem countP_eq_sum {α : Type*} (p : α → Bool) (f : α → ℕ) (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, f a < B) →
      l.countP p = ∑ h ∈ Finset.range B, l.countP (fun a => p a && f a == h)
  | [], _ => by simp
  | a :: l, hl => by
      have ih := countP_eq_sum p f B l (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      simp only [List.countP_cons, Finset.sum_add_distrib, ← ih]
      congr 1
      have ha := hl a List.mem_cons_self
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_range.2 ha) h

/-- **Class counts as sums over heights** (`use = height`, the ordinary columns). -/
theorem classCount_eq_sum (N r : ℕ) :
    classCount (height N) (oddCols N) r =
      ∑ h ∈ Finset.range (N + 2), if h % 4 = r then
        ((oddCols N).filter (fun k => height N k = h)).length else 0 := by
  unfold classCount
  rw [countP_eq_sum _ (height N) (N + 2) _ ?_]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [List.countP_eq_length_filter]
    split_ifs with hh
    · congr 1
      apply List.filter_congr
      intro k _
      by_cases h2 : height N k = h
      · subst h2; simp [hh]
      · simp [h2]
    · simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro k _
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
      intro h1 h2; exact hh (h2 ▸ h1)
  · intro k hk
    rw [mem_oddCols] at hk
    have := (lt_height (i := N + 1) (k := k) (N := N) (by omega) (by omega))
    by_contra hc
    have h := this.1 (by omega)
    have : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    have : k * 2 ^ (N + 1) ≥ 2 ^ (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- **Number of bases** by `n mod 4`: `n, n − 1, n + 1, n` for `n ≡ 0, 1, 2, 3` (TILING v3 §1:
#bases − #pairs = 0, −1, +1, 0; the exponents are the other `2n − #bases`). -/
theorem card_bases_mod4 (n : ℕ) :
    (n % 4 = 0 ∨ n % 4 = 3 → (frameBases (2 * n)).length = n) ∧
    (n % 4 = 1 → (frameBases (2 * n)).length + 1 = n) ∧
    (n % 4 = 2 → (frameBases (2 * n)).length = n + 1) := by
  have h1 := card_frameBases' (2 * n)
  have h2 := card_frameExps (2 * n)
  have e1 : (2 * n + 1) / 2 = n := by omega
  have e2 : 2 * n / 4 = n / 2 := by omega
  have e3 : (2 * n + 2) / 4 = (n + 1) / 2 := by omega
  have e4 : 2 * n / 2 = n := by omega
  rw [e1, e2, e3, e4] at h2
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> omega

/-- **One height, up to 1.** The number of columns of height `L + 1` (`L ≥ 2`) is
`N / 2^(L+2)` or `N / 2^(L+2) + 1`. -/
theorem card_height_approx (N L : ℕ) (hL : 2 ≤ L) :
    N / 2 ^ (L + 2) ≤ ((oddCols N).filter (fun k => height N k = L + 1)).length ∧
    ((oddCols N).filter (fun k => height N k = L + 1)).length ≤ N / 2 ^ (L + 2) + 1 := by
  rw [card_height N L hL]
  have e1 : N / 2 ^ (L + 1) = N / 2 ^ L / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : N / 2 ^ (L + 2) = N / 2 ^ L / 2 / 2 := by
    rw [show L + 2 = L + 1 + 1 by ring, pow_succ, ← Nat.div_div_eq_div_mul, e1]
  rw [e1, e2]
  generalize N / 2 ^ L = b
  omega

end PowerProducts.TileFrame
