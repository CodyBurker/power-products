import Mathlib
import PowerProducts.RoughSeq
import PowerProducts.Holes

/-!
# Chunk squares of construction M1 (scratch, `research/asymptotic_proof.md` §3.1)

A chunk of 96 consecutive indices `[c, c + 96)` of class `s` is partitioned into the 24 squares
`{s ρ_i, s ρ_{i+1}, s ρ_{i+48}, s ρ_{i+49}}`, `i = c, c + 2, …, c + 46`
(`chunkQuads_isSq`, `chunkQuads_flat`). They have shape `(s·g, 210·s)` with `g ∈ {2,4,6,8,10}`
(`chunkQuads_shape`), and the shapes are 96-periodic in `c` (`chunkQuads_shift_shape`).
`runQuads` concatenates `m` consecutive chunks (`runQuads_isSq`, `runQuads_flat`).
-/

namespace PowerProducts

open scoped List

/-- The 24 squares of the 96-index chunk starting at index `c` of class `s`:
{s ρ_i, s ρ_{i+1}, s ρ_{i+48}, s ρ_{i+49}} for i = c, c+2, …, c+46. -/
def chunkQuads (s c : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 24).map (fun j => (s * rho (c + 2 * j), s * rho (c + 2 * j + 1),
    s * rho (c + 2 * j + 48), s * rho (c + 2 * j + 49)))

theorem rho_add_96 (i : ℕ) : rho (i + 96) = rho i + 420 := by
  rw [show i + 96 = i + 48 + 48 by omega, rho_add_48, rho_add_48]

theorem rho_add_49 (i : ℕ) : rho (i + 49) = rho (i + 1) + 210 := by
  rw [show i + 49 = i + 1 + 48 by omega, rho_add_48]

theorem rho_le_add (i k : ℕ) : rho i ≤ rho (i + k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (rho_lt_succ (i + k)).le

theorem chunkQuads_isSq (s c : ℕ) : ∀ q ∈ chunkQuads s c, IsSq q := by
  intro q hq
  simp only [chunkQuads, List.mem_map, List.mem_range] at hq
  obtain ⟨j, -, rfl⟩ := hq
  simp only [IsSq, rho_add_48]
  ring

/-- Index level: the 24 index quadruples of a chunk enumerate `[c, c + 96)`. -/
theorem pairs_eq_range' (c m : ℕ) :
    (List.range m).flatMap (fun j => [c + 2 * j, c + 2 * j + 1]) = List.range' c (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (m + 1) = 2 * m + 2 by ring,
      ← List.range'_append]
    simp [List.range', Nat.add_assoc]

theorem chunk_idx_perm (c : ℕ) :
    ((List.range 24).flatMap (fun j => [c + 2 * j, c + 2 * j + 1, c + 2 * j + 48,
      c + 2 * j + 49])).Perm (List.range' c 96) := by
  have h1 := pairs_eq_range' c 24
  have h2 := pairs_eq_range' (c + 48) 24
  have h3 := List.flatMap_append_perm (List.range 24) (fun j => [c + 2 * j, c + 2 * j + 1])
    (fun j => [c + 48 + 2 * j, c + 48 + 2 * j + 1])
  rw [h1, h2, show (2 * 24 : ℕ) = 48 by rfl, List.range'_append_1] at h3
  have h4 : (fun j => [c + 2 * j, c + 2 * j + 1] ++ [c + 48 + 2 * j, c + 48 + 2 * j + 1]) =
      (fun j => [c + 2 * j, c + 2 * j + 1, c + 2 * j + 48, c + 2 * j + 49]) := by
    funext j
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and]
    omega
  rw [h4] at h3
  exact h3.symm

theorem chunkQuads_flat (s c : ℕ) :
    ((chunkQuads s c).flatMap sqList).Perm ((List.range' c 96).map (fun i => s * rho i)) := by
  have h : (chunkQuads s c).flatMap sqList =
      ((List.range 24).flatMap (fun j => [c + 2 * j, c + 2 * j + 1, c + 2 * j + 48,
        c + 2 * j + 49])).map (fun i => s * rho i) := by
    simp [chunkQuads, sqList, List.flatMap_map, List.map_flatMap]
  rw [h]
  exact (chunk_idx_perm c).map _

/-- `m` consecutive chunks from index `c`. -/
def runQuads (s c m : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range m).flatMap (fun j => chunkQuads s (c + 96 * j))

theorem runQuads_isSq (s c m : ℕ) : ∀ q ∈ runQuads s c m, IsSq q := by
  intro q hq
  simp only [runQuads, List.mem_flatMap] at hq
  obtain ⟨j, -, hj⟩ := hq
  exact chunkQuads_isSq s _ q hj

theorem runQuads_flat (s c m : ℕ) :
    ((runQuads s c m).flatMap sqList).Perm ((List.range' c (96 * m)).map (fun i => s * rho i)) := by
  induction m with
  | zero => simp [runQuads]
  | succ m ih =>
    have e : runQuads s c (m + 1) = runQuads s c m ++ chunkQuads s (c + 96 * m) := by
      simp [runQuads, List.range_succ, List.flatMap_append]
    rw [e, List.flatMap_append, show 96 * (m + 1) = 96 * m + 96 by ring,
      ← List.range'_append_1, List.map_append]
    exact ih.append (chunkQuads_flat s _)

/-- Shape of a quadruple: its two differences. -/
def shape (q : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ := (q.2.1 - q.1, q.2.2.1 - q.1)

/-- Chunk squares have shape (s·g, 210·s) with g ∈ {2,4,6,8,10}. -/
theorem chunkQuads_shape (s c : ℕ) (hs : 0 < s) : ∀ q ∈ chunkQuads s c,
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ (shape q).2 = 210 * s ∧
    ∃ g ∈ ({2, 4, 6, 8, 10} : Finset ℕ), (shape q).1 = s * g := by
  intro q hq
  simp only [chunkQuads, List.mem_map, List.mem_range] at hq
  obtain ⟨j, -, rfl⟩ := hq
  set a := c + 2 * j
  have hlt := rho_lt_succ a
  have hgap := rho_gap a
  simp only [shape, rho_add_48]
  refine ⟨Nat.mul_lt_mul_of_pos_left hlt hs, ?_, ?_, ?_⟩
  · apply Nat.mul_lt_mul_of_pos_left _ hs
    rcases hgap with h | h | h | h | h <;> omega
  · rw [← Nat.mul_sub, Nat.add_sub_cancel_left, Nat.mul_comm]
  · refine ⟨rho (a + 1) - rho a, ?_, (Nat.mul_sub _ _ _).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hgap

/-- Two chunks 96 indices apart have the same shapes, position by position. -/
theorem chunkQuads_shift_shape (s c : ℕ) :
    (chunkQuads s (c + 96)).map shape = (chunkQuads s c).map shape := by
  simp only [chunkQuads, List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, shape]
  have e1 : rho (c + 96 + 2 * j) = rho (c + 2 * j) + 420 := by
    rw [show c + 96 + 2 * j = c + 2 * j + 96 by omega, rho_add_96]
  have e2 : rho (c + 96 + 2 * j + 1) = rho (c + 2 * j + 1) + 420 := by
    rw [show c + 96 + 2 * j + 1 = c + 2 * j + 1 + 96 by omega, rho_add_96]
  have e3 : rho (c + 96 + 2 * j + 48) = rho (c + 2 * j + 48) + 420 := by
    rw [show c + 96 + 2 * j + 48 = c + 2 * j + 48 + 96 by omega, rho_add_96]
  rw [e1, e2, e3]
  have h2 := rho_add_48 (c + 2 * j)
  generalize rho (c + 2 * j) = x at *
  generalize rho (c + 2 * j + 1) = y at *
  generalize rho (c + 2 * j + 48) = z at *
  subst h2
  simp only [Prod.mk.injEq]
  constructor
  · rw [← Nat.mul_sub, ← Nat.mul_sub, Nat.add_sub_add_right]
  · rw [← Nat.mul_sub, ← Nat.mul_sub, Nat.add_sub_add_right]

end PowerProducts
