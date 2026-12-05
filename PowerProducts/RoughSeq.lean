import PowerProducts.Rough
import PowerProducts.Tiling

/-!
# The sequence of 7-rough numbers (period tables of WP3)

`rho i` is the `(i+1)`-th 7-rough number: `rho i = 210·⌊i/48⌋ + RES[i mod 48]`.
* `rho_coprime`, `roughCount_rho` (`Φ(rho i) = i + 1`), `rho_of_coprime` (every 7-rough number is
  some `rho i`), `rho_add_48`;
* `rho_gap`: consecutive gaps are in `{2, 4, 6, 8, 10}` (the gap set GAPS of the class scheme).
-/

namespace PowerProducts

/-- The 48 residues mod 210 coprime to 210, in increasing order. -/
def RES : List ℕ := [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169,
  173, 179, 181, 187, 191, 193, 197, 199, 209]

/-- The `(i+1)`-th 7-rough number. -/
def rho (i : ℕ) : ℕ := 210 * (i / 48) + RES.getD (i % 48) 0

theorem RES_spec : ∀ j < 48, Nat.Coprime (RES.getD j 0) 210 ∧ roughCount (RES.getD j 0) = j + 1 ∧
    RES.getD j 0 < 210 := by decide +kernel

theorem RES_gap : ∀ j < 48, let g := (if j = 47 then 211 else RES.getD (j + 1) 0) - RES.getD j 0;
    g = 2 ∨ g = 4 ∨ g = 6 ∨ g = 8 ∨ g = 10 := by decide +kernel

theorem RES_complete : ∀ r < 210, Nat.Coprime r 210 → RES.getD (roughCount r - 1) 0 = r ∧
    0 < roughCount r := by decide +kernel

theorem roughCount_le_48 : ∀ r < 210, roughCount r ≤ 48 := by decide +kernel

theorem rho_add_48 (i : ℕ) : rho (i + 48) = rho i + 210 := by
  simp only [rho, Nat.add_mod_right, show (i + 48) / 48 = i / 48 + 1 by omega]; ring

theorem rho_coprime (i : ℕ) : Nat.Coprime (rho i) 210 := by
  have h := (RES_spec (i % 48) (Nat.mod_lt _ (by norm_num))).1
  simp only [rho]
  rw [Nat.coprime_comm] at h ⊢
  rw [show 210 * (i / 48) + RES.getD (i % 48) 0 = RES.getD (i % 48) 0 + 210 * (i / 48) by ring,
    Nat.coprime_add_mul_left_right]
  exact h

theorem roughCount_rho (i : ℕ) : roughCount (rho i) = i + 1 := by
  obtain ⟨-, h2, -⟩ := RES_spec (i % 48) (Nat.mod_lt _ (by norm_num))
  simp only [rho, roughCount_mul_add, h2]
  omega

theorem rho_of_coprime {x : ℕ} (hx : Nat.Coprime x 210) : rho (roughCount x - 1) = x := by
  have hr : Nat.Coprime (x % 210) 210 := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm] at *
    simpa [Nat.coprime_comm] using hx
  obtain ⟨h1, h2⟩ := RES_complete (x % 210) (Nat.mod_lt _ (by norm_num)) hr
  have hx' : x = 210 * (x / 210) + x % 210 := (Nat.div_add_mod x 210).symm
  have hc : roughCount x = 48 * (x / 210) + roughCount (x % 210) := by
    conv_lhs => rw [hx']
    exact roughCount_mul_add _ _
  have hle : roughCount (x % 210) ≤ 48 := roughCount_le_48 _ (Nat.mod_lt _ (by norm_num))
  have hidx : roughCount x - 1 = 48 * (x / 210) + (roughCount (x % 210) - 1) := by omega
  simp only [rho, hidx]
  rw [show (48 * (x / 210) + (roughCount (x % 210) - 1)) / 48 = x / 210 by omega,
    show (48 * (x / 210) + (roughCount (x % 210) - 1)) % 48 = roughCount (x % 210) - 1 by omega, h1]
  omega

theorem rho_gap (i : ℕ) : rho (i + 1) - rho i = 2 ∨ rho (i + 1) - rho i = 4 ∨
    rho (i + 1) - rho i = 6 ∨ rho (i + 1) - rho i = 8 ∨ rho (i + 1) - rho i = 10 := by
  have hg := RES_gap (i % 48) (Nat.mod_lt _ (by norm_num))
  simp only at hg
  have hr := (RES_spec (i % 48) (Nat.mod_lt _ (by norm_num))).2.2
  simp only [rho]
  by_cases h : i % 48 = 47
  · rw [if_pos h] at hg
    have h1 : (i + 1) / 48 = i / 48 + 1 := by omega
    have h2 : (i + 1) % 48 = 0 := by omega
    rw [h1, h2, h]
    rw [h] at hg hr
    have : RES.getD 0 0 = 1 := rfl
    omega
  · rw [if_neg h] at hg
    have h1 : (i + 1) / 48 = i / 48 := by omega
    have h2 : (i + 1) % 48 = i % 48 + 1 := by omega
    rw [h1, h2]
    omega

theorem rho_lt_succ (i : ℕ) : rho i < rho (i + 1) := by
  have := rho_gap i
  rcases this with h | h | h | h | h <;>
  · by_contra hc
    omega

end PowerProducts
