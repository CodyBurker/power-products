import PowerProducts
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Basic lemmas about the Power Products specification

Foundational facts about `prodPow`, `flattenPairs` and `isPermOfRange` from the immutable
specification `PowerProducts.lean`, for use in symbolic-`n` constructions.

Main results:
* `prodPow_eq_prod`: `prodPow` is the list product of the powers `a ^ b`.
* `prodPow_append`, `prodPow_perm`: `prodPow` is multiplicative and order-independent.
* `flattenPairs_eq_flatMap`, `flattenPairs_append`, `length_flattenPairs`,
  `flattenPairs_perm`: structural facts about `flattenPairs`.
* `isPermOfRange_iff`: the Boolean check is exactly "is a permutation of `[1, ..., m]`".
* `Solution.perm`, `Solution.nodup`, `Solution.mem_iff`, `Solution.length`: what a solution's
  `valid` field means.
* `Solution.ofPerm`, `Solution.swap`: convenient ways to build solutions.
-/

namespace PowerProducts

/-! ## `prodPow` -/

theorem foldl_prodPow_eq (ps : List (Nat × Nat)) (acc : Nat) :
    ps.foldl (fun acc (a, b) => acc * a ^ b) acc = acc * (ps.map (fun p => p.1 ^ p.2)).prod := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp [ih, Nat.mul_assoc]

theorem prodPow_eq_prod (ps : List (Nat × Nat)) :
    prodPow ps = (ps.map (fun p => p.1 ^ p.2)).prod := by
  unfold prodPow
  rw [foldl_prodPow_eq, Nat.one_mul]

@[simp] theorem prodPow_nil : prodPow [] = 1 := rfl

@[simp] theorem prodPow_cons (a b : Nat) (ps : List (Nat × Nat)) :
    prodPow ((a, b) :: ps) = a ^ b * prodPow ps := by
  simp [prodPow_eq_prod]

theorem prodPow_singleton (a b : Nat) : prodPow [(a, b)] = a ^ b := by
  simp

@[simp] theorem prodPow_append (ps qs : List (Nat × Nat)) :
    prodPow (ps ++ qs) = prodPow ps * prodPow qs := by
  simp [prodPow_eq_prod]

theorem prodPow_perm {ps qs : List (Nat × Nat)} (h : ps.Perm qs) :
    prodPow ps = prodPow qs := by
  rw [prodPow_eq_prod, prodPow_eq_prod]
  exact (h.map _).prod_eq

/-! ## `flattenPairs` -/

theorem flattenPairs_eq_flatMap (ps : List (Nat × Nat)) :
    flattenPairs ps = ps.flatMap (fun p => [p.1, p.2]) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp [flattenPairs, ih]

@[simp] theorem flattenPairs_nil : flattenPairs [] = [] := rfl

@[simp] theorem flattenPairs_cons (a b : Nat) (ps : List (Nat × Nat)) :
    flattenPairs ((a, b) :: ps) = a :: b :: flattenPairs ps := rfl

@[simp] theorem flattenPairs_append (ps qs : List (Nat × Nat)) :
    flattenPairs (ps ++ qs) = flattenPairs ps ++ flattenPairs qs := by
  simp [flattenPairs_eq_flatMap]

@[simp] theorem length_flattenPairs (ps : List (Nat × Nat)) :
    (flattenPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp [ih]
    omega

theorem mem_flattenPairs {x : Nat} {ps : List (Nat × Nat)} :
    x ∈ flattenPairs ps ↔ ∃ p ∈ ps, x = p.1 ∨ x = p.2 := by
  simp [flattenPairs_eq_flatMap]

theorem flattenPairs_perm {ps qs : List (Nat × Nat)} (h : ps.Perm qs) :
    (flattenPairs ps).Perm (flattenPairs qs) := by
  rw [flattenPairs_eq_flatMap, flattenPairs_eq_flatMap]
  exact h.flatMap_right _

/-! ## `isPermOfRange` -/

theorem isPermOfRange_iff {xs : List Nat} {m : Nat} :
    isPermOfRange xs m = true ↔ xs.Perm (List.range' 1 m) := by
  unfold isPermOfRange
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨hlen, hall⟩
    have hsub : (List.range' 1 m).Subperm xs :=
      List.subperm_of_subset List.nodup_range' (fun k hk => hall k hk)
    exact (hsub.perm_of_length_le (by simp [hlen])).symm
  · intro h
    refine ⟨by simpa using h.length_eq, fun k hk => h.symm.subset hk⟩

theorem Solution.perm {n : Nat} (s : Solution n) :
    (flattenPairs (s.lhs ++ s.rhs)).Perm (List.range' 1 (2 * n)) :=
  isPermOfRange_iff.mp s.valid

theorem Solution.nodup {n : Nat} (s : Solution n) : (flattenPairs (s.lhs ++ s.rhs)).Nodup :=
  s.perm.nodup_iff.mpr List.nodup_range'

theorem Solution.mem_iff {n : Nat} (s : Solution n) {x : Nat} :
    x ∈ flattenPairs (s.lhs ++ s.rhs) ↔ 1 ≤ x ∧ x ≤ 2 * n := by
  rw [s.perm.mem_iff, List.mem_range'_1]
  omega

theorem Solution.length {n : Nat} (s : Solution n) : s.lhs.length + s.rhs.length = n := by
  have h := s.perm.length_eq
  simp at h
  omega

/-! ## Constructing solutions -/

/-- Build a solution from a `List.Perm` proof instead of the Boolean check. -/
def Solution.ofPerm (n : Nat) (lhs rhs : List (Nat × Nat))
    (hperm : (flattenPairs (lhs ++ rhs)).Perm (List.range' 1 (2 * n)))
    (heq : prodPow lhs = prodPow rhs) : Solution n where
  lhs := lhs
  rhs := rhs
  valid := isPermOfRange_iff.mpr hperm
  eqProd := heq

/-- Exchange the two sides of a solution. -/
def Solution.swap {n : Nat} (s : Solution n) : Solution n :=
  Solution.ofPerm n s.rhs s.lhs
    ((flattenPairs_perm List.perm_append_comm).trans s.perm) s.eqProd.symm

@[simp] theorem Solution.ofPerm_lhs (n : Nat) (lhs rhs : List (Nat × Nat)) (hperm heq) :
    (Solution.ofPerm n lhs rhs hperm heq).lhs = lhs := rfl

@[simp] theorem Solution.ofPerm_rhs (n : Nat) (lhs rhs : List (Nat × Nat)) (hperm heq) :
    (Solution.ofPerm n lhs rhs hperm heq).rhs = rhs := rfl

@[simp] theorem Solution.swap_lhs {n : Nat} (s : Solution n) : s.swap.lhs = s.rhs := rfl

@[simp] theorem Solution.swap_rhs {n : Nat} (s : Solution n) : s.swap.rhs = s.lhs := rfl

end PowerProducts
