import PowerProducts.Gadget

/-!
# Counting 7-smooth numbers (Ψ(A, 7) is polylogarithmic)

* `V4.exps_le_log`: every exponent of a vector with `val v ≤ A` is at most `log₂ A`;
* `card_val_le`: at most `(log₂ A + 1)⁴` exponent vectors have value `≤ A`;
* `card_smooth_le`: at most `(log₂ A + 1)⁴` numbers in `[1, A]` have rough part `1`;
* `polylog_le_linear`: `C · (log₂ A + 1)⁴ ≤ A` for all large `A`.
-/

namespace PowerProducts

theorem V4.exps_le_log {v : V4} {A : ℕ} (h : V4.val v ≤ A) :
    v.1 ≤ Nat.log 2 A ∧ v.2.1 ≤ Nat.log 2 A ∧ v.2.2.1 ≤ Nat.log 2 A ∧
      v.2.2.2 ≤ Nat.log 2 A := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [V4.val] at h ⊢
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have hc : 1 ≤ 5 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have hd : 1 ≤ 7 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hb' : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
  have hc' : 2 ^ c ≤ 5 ^ c := Nat.pow_le_pow_left (by norm_num) c
  have hd' : 2 ^ d ≤ 7 ^ d := Nat.pow_le_pow_left (by norm_num) d
  -- each factor is at most the product
  have k1 : 2 ^ a ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d :=
    Nat.le_mul_of_pos_right _ (by omega) |>.trans
      (Nat.le_mul_of_pos_right _ (by omega)) |>.trans (Nat.le_mul_of_pos_right _ (by omega))
  have k2 : 3 ^ b ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d :=
    (Nat.le_mul_of_pos_left _ (by omega)) |>.trans
      (Nat.le_mul_of_pos_right _ (by omega)) |>.trans (Nat.le_mul_of_pos_right _ (by omega))
  have k3 : 5 ^ c ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))) |>.trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have k4 : 7 ^ d ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  exact ⟨Nat.le_log_of_pow_le (by norm_num) (k1.trans h),
    Nat.le_log_of_pow_le (by norm_num) (hb'.trans (k2.trans h)),
    Nat.le_log_of_pow_le (by norm_num) (hc'.trans (k3.trans h)),
    Nat.le_log_of_pow_le (by norm_num) (hd'.trans (k4.trans h))⟩

/-- The exponent box `[0, L]⁴`. -/
def expBox (L : ℕ) : Finset V4 :=
  Finset.range (L + 1) ×ˢ Finset.range (L + 1) ×ˢ Finset.range (L + 1) ×ˢ Finset.range (L + 1)

theorem card_expBox (L : ℕ) : (expBox L).card = (L + 1) ^ 4 := by
  simp only [expBox, Finset.card_product, Finset.card_range]
  ring

theorem mem_expBox_of_val_le {v : V4} {A : ℕ} (h : V4.val v ≤ A) :
    v ∈ expBox (Nat.log 2 A) := by
  obtain ⟨h1, h2, h3, h4⟩ := V4.exps_le_log h
  simp only [expBox, Finset.mem_product, Finset.mem_range]
  omega

/-- Box bound: at most (log₂ A + 1)⁴ exponent vectors have value ≤ A. -/
theorem card_val_le (A : ℕ) (s : Finset V4) (hs : ∀ v ∈ s, V4.val v ≤ A) :
    s.card ≤ (Nat.log 2 A + 1) ^ 4 := by
  rw [← card_expBox]
  exact Finset.card_le_card (fun v hv => mem_expBox_of_val_le (hs v hv))

/-- The 7-smooth numbers in [1, A] (those with rough part 1) number at most (log₂ A + 1)⁴. -/
theorem card_smooth_le (A : ℕ) :
    ((Finset.Icc 1 A).filter (fun x => rough x = 1)).card ≤ (Nat.log 2 A + 1) ^ 4 := by
  rw [← card_expBox]
  refine Finset.card_le_card_of_injOn sv ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have e := val_sv_mul_rough (show 0 < x by omega)
    rw [h3, mul_one] at e
    exact mem_expBox_of_val_le (by rw [e]; exact h2)
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
    have ex := val_sv_mul_rough (show 0 < x by omega)
    have ey := val_sv_mul_rough (show 0 < y by omega)
    rw [hx.2, mul_one] at ex
    rw [hy.2, mul_one] at ey
    rw [← ex, ← ey, hxy]

/-- `(m + 1)⁵ ≤ 2 m⁵` for `m ≥ 24`. -/
theorem succ_pow_five_le {m : ℕ} (hm : 24 ≤ m) : (m + 1) ^ 5 ≤ 2 * m ^ 5 := by
  have h1 : 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 ≤ m ^ 5 := by
    have step : ∀ k, 24 * m ^ k ≤ m ^ (k + 1) := fun k => by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hm
    have a1 := step 1
    have a2 := step 2
    have a3 := step 3
    have a4 := step 4
    simp only [pow_one, Nat.reduceAdd] at a1 a2 a3 a4
    omega
  have : (m + 1) ^ 5 = m ^ 5 + (5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1) := by ring
  omega

/-- `(L + 1)⁵ ≤ 2^L` for `L ≥ 23`. -/
theorem pow_five_le_two_pow {L : ℕ} (hL : 23 ≤ L) : (L + 1) ^ 5 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    calc (L + 1 + 1) ^ 5 ≤ 2 * (L + 1) ^ 5 := succ_pow_five_le (by omega)
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (L + 1) := by ring

/-- Polylog versus linear. -/
theorem polylog_le_linear (C : ℕ) : ∃ A₀, ∀ A ≥ A₀, C * (Nat.log 2 A + 1) ^ 4 ≤ A := by
  refine ⟨2 ^ max C 23, fun A hA => ?_⟩
  have hA0 : A ≠ 0 := by have := Nat.one_le_two_pow (n := max C 23); omega
  set L := Nat.log 2 A with hLdef
  have hL : max C 23 ≤ L := Nat.le_log_of_pow_le (by norm_num) hA
  have hC : C ≤ L + 1 := by omega
  calc C * (L + 1) ^ 4 ≤ (L + 1) * (L + 1) ^ 4 := Nat.mul_le_mul_right _ hC
    _ = (L + 1) ^ 5 := by ring
    _ ≤ 2 ^ L := pow_five_le_two_pow (by omega)
    _ ≤ A := Nat.pow_log_le_self 2 hA0

end PowerProducts
