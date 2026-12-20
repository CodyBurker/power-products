import Slide.Spec

/-!
# `PackObl`: every column has usable height `≥ 3` (agent LN, round 6)

* column 1: height `⌊log₂ 2n⌋ + 1 ≥ 13`, usable height `≥ 11`;
* column `p = sqp n` (`n ≡ 1 mod 4`): `p ≥ 63` and `8p ≤ p² ≤ n`, so height `≥ 4`, usable `≥ 3`;
* every other column: usable height = height `≥ 3` (`height_ge_three`).

`start + use ≤ height` is `start_add_use_le` (`Slide/Balance.lean`).
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-- `p = sqp n ≥ 63` for `n ≥ 4096` -/
theorem sqp_ge {n : ℕ} (hn : 4096 ≤ n) : 63 ≤ sqp n := by
  obtain ⟨-, -, h3⟩ := sqp_spec n (by omega)
  by_contra h
  have : sqp n + 2 ≤ 64 := by omega
  have : (sqp n + 2) * (sqp n + 2) ≤ 64 * 64 := Nat.mul_le_mul this this
  omega

/-- `8p ≤ 2n` for `p = sqp n` -/
theorem eight_sqp_le {n : ℕ} (hn : 4096 ≤ n) : 8 * sqp n ≤ 2 * n := by
  obtain ⟨-, h2, -⟩ := sqp_spec n (by omega)
  have h := sqp_ge hn
  have : 4 * sqp n ≤ sqp n * sqp n := Nat.mul_le_mul_right _ (by omega)
  omega

theorem height_ge_of {N k i : ℕ} (hk : 1 ≤ k) (h : k * 2 ^ i ≤ N) : i + 1 ≤ height N k := by
  have hkN : k ≤ N := le_trans (Nat.le_mul_of_pos_right k (Nat.two_pow_pos i)) h
  exact (lt_height hk hkN).2 h

theorem pack_spec (n : ℕ) (hn : n₀ ≤ n) : PackSpec n := by
  unfold n₀ at hn
  intro k hk
  refine ⟨?_, start_add_use_le n k⟩
  have hk' := mem_oddCols.1 hk
  have h3 := height_ge_three_of_mem hk
  unfold use start
  by_cases h1 : k = 1
  · subst h1
    have : 13 ≤ height (2 * n) 1 := height_ge_of (i := 12) le_rfl (by norm_num; omega)
    split_ifs <;> omega
  · by_cases hp : n % 4 = 1 ∧ k = sqp n
    · obtain ⟨-, rfl⟩ := hp
      have : 4 ≤ height (2 * n) (sqp n) :=
        height_ge_of (i := 3) (by omega) (by have := eight_sqp_le hn; norm_num; omega)
      split_ifs <;> omega
    · split_ifs <;> omega

/-- **`PackObl`** -/
theorem pack_obl : PackObl := pack_spec

end PowerProducts.Slide
