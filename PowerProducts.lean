/-!
# Erich Friedman's "Power Products" Conjecture (Math Magic, December 2000)

Source: https://erich-friedman.github.io/mathmagic/1200.html

Statement:
For every integer `n ≥ 3`, the integers `1, 2, ..., 2n` can be partitioned into `n` ordered pairs
`(aᵢ, bᵢ)` and split into two sides `lhs` and `rhs` such that:
  ∏_{(a, b) ∈ lhs} a ^ b = ∏_{(c, d) ∈ rhs} c ^ d.

Note: This file uses only Lean 4 core (`Init`), with no external Mathlib dependency.
-/

namespace PowerProducts

/-- Flatten a list of pairs `[(a₁, b₁), ...]` into `[a₁, b₁, ...]`. -/
def flattenPairs : List (Nat × Nat) → List Nat
  | [] => []
  | (a, b) :: rest => a :: b :: flattenPairs rest

/--
Computable permutation check against `[1, 2, ..., m]`:
A list `xs` of length `m` that contains every `k ∈ {1, ..., m}` is a permutation of `1..m`
by the pigeonhole principle.
-/
def isPermOfRange (xs : List Nat) (m : Nat) : Bool :=
  xs.length == m && (List.range' 1 m).all (fun k => xs.contains k)

/-- Evaluate `∏_{(a, b) ∈ ps} a ^ b`. -/
def prodPow (ps : List (Nat × Nat)) : Nat :=
  ps.foldl (fun acc (a, b) => acc * a ^ b) 1

/-- A certified solution for a given `n`. -/
structure Solution (n : Nat) where
  lhs : List (Nat × Nat)
  rhs : List (Nat × Nat)
  valid : isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true
  eqProd : prodPow lhs = prodPow rhs

/-- Erich Friedman's December 2000 Power Products Conjecture. -/
def PowerProductConjecture : Prop :=
  ∀ n : Nat, n ≥ 3 → Nonempty (Solution n)

/-! ## Automated Certificates for Small `n` -/

theorem certified_n_3 : Nonempty (Solution 3) :=
  ⟨{ lhs := [(4, 3)],
     rhs := [(2, 6), (1, 5)],
     valid := by decide,
     eqProd := by decide }⟩

theorem certified_n_4 : Nonempty (Solution 4) :=
  ⟨{ lhs := [(8, 5), (1, 7)],
     rhs := [(2, 3), (4, 6)],
     valid := by decide,
     eqProd := by decide }⟩

theorem certified_n_5 : Nonempty (Solution 5) :=
  ⟨{ lhs := [(2, 7), (4, 3), (9, 5)],
     rhs := [(6, 10), (8, 1)],
     valid := by decide,
     eqProd := by decide }⟩

theorem certified_n_6 : Nonempty (Solution 6) :=
  ⟨{ lhs := [(1, 12), (2, 11), (3, 10), (6, 4)],
     rhs := [(9, 7), (8, 5)],
     valid := by decide,
     eqProd := by decide }⟩

end PowerProducts
