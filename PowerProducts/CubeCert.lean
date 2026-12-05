import PowerProducts.Cube
import Mathlib.Data.Nat.Bitwise

/-!
# Certificates assembled from cube gadgets

Support for large-`n` certificates produced by `scripts/cube_lean.py`: a solution is a list of
cube gadgets (each balanced by `cube_balanced`, never evaluated) plus a small repaired part
(checked by `decide`). The permutation condition is checked through a bitmask, which the kernel
evaluates with GMP arithmetic in `O(n)` steps instead of the `O(n²)` steps of `isPermOfRange`.

Main results:
* `CubeParams`, `cubesLhs`, `cubesRhs`, `prodPow_cubesLhs_eq`: lists of cube gadgets balance.
* `bitsOf`, `testBit_bitsOf`: the bitmask of a list of naturals.
* `fastPermCheck`, `isPermOfRange_of_fastPermCheck`: a fast sufficient check for `isPermOfRange`.
-/

namespace PowerProducts

/-! ## Lists of cube gadgets -/

/-- The parameters of one cube gadget: bases `C·P_i·Q_j·R_l`, exponents `e + iα + jβ + lγ`. -/
structure CubeParams where
  C : ℕ
  P0 : ℕ
  P1 : ℕ
  Q0 : ℕ
  Q1 : ℕ
  R0 : ℕ
  R1 : ℕ
  e : ℕ
  α : ℕ
  β : ℕ
  γ : ℕ

/-- Left side (even corners) of the gadget. -/
def CubeParams.lhs (g : CubeParams) : List (ℕ × ℕ) :=
  cubeLhs g.C g.P0 g.P1 g.Q0 g.Q1 g.R0 g.R1 g.e g.α g.β g.γ

/-- Right side (odd corners) of the gadget. -/
def CubeParams.rhs (g : CubeParams) : List (ℕ × ℕ) :=
  cubeRhs g.C g.P0 g.P1 g.Q0 g.Q1 g.R0 g.R1 g.e g.α g.β g.γ

/-- Concatenated left sides of a list of gadgets. -/
def cubesLhs (gs : List CubeParams) : List (ℕ × ℕ) := gs.flatMap CubeParams.lhs

/-- Concatenated right sides of a list of gadgets. -/
def cubesRhs (gs : List CubeParams) : List (ℕ × ℕ) := gs.flatMap CubeParams.rhs

theorem prodPow_cubesLhs_eq (gs : List CubeParams) :
    prodPow (cubesLhs gs) = prodPow (cubesRhs gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [cubesLhs, cubesRhs, List.flatMap_cons] at ih ⊢
    exact prodPow_append_balanced (prodPow_cubeLhs_eq _ _ _ _ _ _ _ _ _ _ _) ih

/-! ## A fast permutation check -/

/-- The bitmask of a list: bit `x` is set iff `x` occurs in the list. -/
def bitsOf (xs : List ℕ) : ℕ := xs.foldr (fun x acc => acc ||| 1 <<< x) 0

theorem testBit_bitsOf (xs : List ℕ) (k : ℕ) : (bitsOf xs).testBit k = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp [bitsOf]
  | cons x xs ih =>
    simp only [bitsOf, List.foldr_cons, Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, List.mem_cons] at ih ⊢
    rw [ih]
    constructor <;> rintro (h | h) <;> simp [h]

/-- Sufficient for `isPermOfRange xs m`: the right length, and every bit `1..m` set. -/
def fastPermCheck (xs : List ℕ) (m : ℕ) : Bool :=
  xs.length == m && bitsOf xs == (2 ^ m - 1) <<< 1

theorem isPermOfRange_of_fastPermCheck {xs : List ℕ} {m : ℕ} (h : fastPermCheck xs m = true) :
    isPermOfRange xs m = true := by
  simp only [fastPermCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hbits⟩ := h
  simp only [isPermOfRange, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, List.mem_range'_1]
  refine ⟨hlen, fun k hk => ?_⟩
  rw [← testBit_bitsOf, hbits, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-! ## Sanity check -/

example : isPermOfRange [3, 1, 4, 2, 6, 5] 6 = true :=
  isPermOfRange_of_fastPermCheck (by decide)

end PowerProducts
