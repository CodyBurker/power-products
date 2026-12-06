import Mathlib

/-!
# Residue table for the density lemma D2 (`notes.md` §3)

`good x`: the 7-smooth part of `x` is 1, 2, 3 or 4 (as `s ∣ x ∧ gcd (x / s) 210 = 1` for some
`s ∈ {1, 2, 3, 4}`). It depends only on `x mod 2520`. Every window of 72 consecutive integers holds
three consecutive good integers (`run_in_window`).
-/

namespace PowerProducts
namespace FLD

def good (x : ℕ) : Bool :=
  [1, 2, 3, 4].any (fun s => x % s == 0 && Nat.gcd (x / s) 210 == 1)

def run3 (x : ℕ) : Bool := good x && good (x + 1) && good (x + 2)

/-- Kernel-checked table: from every residue, a 3-run starts within 70 steps. -/
theorem table72 : (List.range 2520).all
    (fun r => (List.range 70).any (fun t => run3 (r + t))) = true := by decide +kernel

/-- One residue class `s ∈ {1,2,3,4}`: the test depends only on `x mod 2520`. -/
theorem good_s_mod (s x : ℕ) (hs : s ∣ 12) (hs0 : 0 < s) :
    (x % s == 0 && Nat.gcd (x / s) 210 == 1) =
      (x % 2520 % s == 0 && Nat.gcd (x % 2520 / s) 210 == 1) := by
  obtain ⟨m, hm⟩ := hs
  have h2520 : 2520 = s * (210 * m) := by rw [← Nat.mul_assoc, Nat.mul_comm s 210, Nat.mul_assoc, ← hm]
  have e1 : x % s = x % 2520 % s := by
    rw [Nat.mod_mod_of_dvd x ⟨210 * m, h2520⟩]
  have key : x % 2520 + s * (x / 2520 * m * 210) = x := by
    have h1 := Nat.mod_add_div x 2520
    have h2 : s * (x / 2520 * m * 210) = 2520 * (x / 2520) := by rw [h2520]; ring
    omega
  have e2 : x / s = x % 2520 / s + (x / 2520 * m) * 210 := by
    conv_lhs => rw [← key]
    rw [Nat.add_mul_div_left _ _ hs0]
  rw [e1, e2, Nat.gcd_add_mul_right_left]

theorem good_mod (x : ℕ) : good x = good (x % 2520) := by
  simp only [good, List.any_cons, List.any_nil, Bool.or_false]
  rw [good_s_mod 1 x (by norm_num) (by norm_num), good_s_mod 2 x (by norm_num) (by norm_num),
    good_s_mod 3 x (by norm_num) (by norm_num), good_s_mod 4 x (by norm_num) (by norm_num)]

theorem run3_shift (z t : ℕ) : run3 (z + t) = run3 (z % 2520 + t) := by
  have h : ∀ i, good (z + t + i) = good (z % 2520 + t + i) := fun i => by
    rw [good_mod (z + t + i), good_mod (z % 2520 + t + i)]
    congr 1
    omega
  have h0 := h 0
  simp only [Nat.add_zero] at h0
  simp only [run3]
  rw [h0, h 1, h 2]

/-- First 3-run within 70 steps. -/
def fr (z : ℕ) : Option ℕ := (List.range 70).find? (fun t => run3 (z + t))

def two (r : ℕ) : Bool :=
  match fr r with
  | some t1 =>
    match fr (r + t1 + 3) with
    | some t2 => decide (t1 + 3 + t2 + 2 ≤ 126)
    | none => false
  | none => false

/-- Kernel-checked: two disjoint 3-runs in every window of 127 (residues mod 2520). -/
theorem table127 : (List.range 2520).all two = true := by decide +kernel

theorem run_of_fr {z t : ℕ} (h : fr z = some t) : run3 (z + t) = true := by
  have := List.find?_some h
  simpa using this

/-- Every window `[z, z + 127)` contains two disjoint 3-runs `x₁ + 3 ≤ x₂`. -/
theorem two_runs (z : ℕ) : ∃ t1 t2, t1 + 3 ≤ t2 ∧ t2 + 2 ≤ 126 ∧
    run3 (z + t1) = true ∧ run3 (z + t2) = true := by
  have hr : two (z % 2520) = true := by
    have := List.all_eq_true.1 table127 (z % 2520) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
    exact this
  unfold two at hr
  split at hr
  · rename_i t1 h1
    split at hr
    · rename_i t2 h2
      refine ⟨t1, t1 + 3 + t2, by omega, by simpa using hr, ?_, ?_⟩
      · rw [run3_shift]; exact run_of_fr h1
      · have := run_of_fr h2
        rw [show z % 2520 + t1 + 3 + t2 = z % 2520 + (t1 + 3 + t2) by ring, ← run3_shift] at this
        exact this
    · exact absurd hr (by simp)
  · exact absurd hr (by simp)

end FLD
end PowerProducts

#print axioms PowerProducts.FLD.table72
#print axioms PowerProducts.FLD.two_runs
