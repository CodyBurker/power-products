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

end FLD
end PowerProducts

#print axioms PowerProducts.FLD.table72
