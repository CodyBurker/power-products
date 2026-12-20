import LN.Families

/-!
# Exact `D` and `|D| ≤ 3N` per tile type; the parity switch (agent LN, round 4, task 4)

`D b = wsum 0 b` (the level-weighted signed sum; placement-independent for zero-sum blocks).
For the unsorted greedy wrapper `solution_of_inventory_unsorted` (hypothesis `hM` with `M = 3N`):

| tile | block | exact `D` | lemma |
|---|---|---|---|
| triple `{s, v ‖ s+v}` | `tripleBlock s v` | `v − s` | `tripleBlock_absD` |
| triple, switched order | `tripleBlock' s v` | `v + 2s` | `tripleBlock'_absD` |
| five | `fiveBlock s v x` | `v − s − x + 8` | `fiveBlock_absD` |
| six (forms 1, 3) | `six1 y`, `six3 y` | `y` | `six1_absD`, `six3_absD` |
| pair quad / hole-pair quad | `pairBlock d x y` | `y − x + 2d` | `pairBlock_absD` |
| window quad `{w, w+4 ‖ w+1, w+3}` | `windowQuadA w` | `5` | `windowQuadA_absD` |
| window quad `{w, w+4 ‖ w−1, w+5}` | `windowQuadB w` | `3` | `windowQuadB_absD` |
| 1-triple `{1, N−2 ‖ N−1}` | `tripleBlock 1 (N−2)` | `N − 3` | `oneTriple_absD` |

`triple_parity_switch`: the two orders of a triple are permutations of each other (same cells on
the same sides, both zero-sum), and their `D` differ by `3s`, which is odd for odd `s`: one triple
with odd `s` switches the parity of `Σ D` (hypothesis `hpar`).

Note: the round-3 `windowQuad w` (order `w+, (w+4)+, (w+1)−, (w+3)−`) has `D = −4w − 7`, of size
about `4N`; the slide design should use `windowQuadA` (or `windowQuadB`) instead.
-/

namespace PowerProducts.TileFrame

/-! ## The parity switch -/

theorem tripleBlock_perm (s v : ℕ) : (tripleBlock' s v).Perm (tripleBlock s v) := by
  rw [List.perm_iff_count]; intro a
  simp only [tripleBlock, tripleBlock', List.count_cons, List.count_nil]; omega

theorem triple_parity_switch (s v : ℕ) :
    wsum 0 (tripleBlock' s v) - wsum 0 (tripleBlock s v) = 3 * (s : ℤ) ∧
    (s % 2 = 1 → ¬ (Even (wsum 0 (tripleBlock' s v)) ↔ Even (wsum 0 (tripleBlock s v)))) := by
  rw [tripleBlock_D, tripleBlock'_D]
  refine ⟨by ring, fun hs h => ?_⟩
  have hodd : Odd (s : ℤ) := by
    rw [Int.odd_iff]; exact_mod_cast (by omega : (s : ℕ) % 2 = 1)
  have e : (v : ℤ) + 2 * s = ((v : ℤ) - s) + 3 * s := by ring
  rw [e] at h
  rcases Int.even_or_odd ((v : ℤ) - s) with he | ho
  · have := h.2 he
    have h3 : Odd (3 * (s : ℤ)) := Odd.mul (by decide) hodd
    exact (Int.not_even_iff_odd.2 h3) ((Int.even_add.1 this).1 he)
  · have h3 : Odd (3 * (s : ℤ)) := Odd.mul (by decide) hodd
    have := ho.add_odd h3
    exact (Int.not_even_iff_odd.2 ho) (h.1 this)

/-! ## New window-quad orders -/

/-- `{w, w+4 ‖ w+1, w+3}` in the order `w+, (w+1)−, (w+3)−, (w+4)+` -/
def windowQuadA (w : ℕ) : Block := [(w, true), (w + 1, false), (w + 3, false), (w + 4, true)]

/-- `{w, w+4 ‖ w−1, w+5}` (for `w ≥ 1`) in the order `w+, (w−1)−, (w+5)−, (w+4)+` -/
def windowQuadB (w : ℕ) : Block := [(w, true), (w - 1, false), (w + 5, false), (w + 4, true)]

theorem windowQuadA_ssum (w : ℕ) : ssum (windowQuadA w) = 0 := by
  simp [windowQuadA, ssum, sgn]

theorem windowQuadB_ssum {w : ℕ} (hw : 1 ≤ w) : ssum (windowQuadB w) = 0 := by
  simp [windowQuadB, ssum, sgn, Nat.cast_sub hw]; ring

theorem windowQuadA_D (w : ℕ) : wsum 0 (windowQuadA w) = 5 := by
  simp [windowQuadA, wsum, sgn]; ring

theorem windowQuadB_D {w : ℕ} (hw : 1 ≤ w) : wsum 0 (windowQuadB w) = 3 := by
  simp [windowQuadB, wsum, sgn, Nat.cast_sub hw]; ring

theorem windowQuadA_perm (w : ℕ) : (windowQuadA w).Perm (windowQuad w) := by
  rw [List.perm_iff_count]; intro a
  simp only [windowQuadA, windowQuad, List.count_cons, List.count_nil]; omega

theorem windowQuadB_perm (w : ℕ) : (windowQuadB w).Perm (windowQuad' w) := by
  rw [List.perm_iff_count]; intro a
  simp only [windowQuadB, windowQuad', List.count_cons, List.count_nil]; omega

theorem pairBlock_D (d x y : ℕ) : wsum 0 (pairBlock d x y) = (y : ℤ) - x + 2 * d := by
  simp [pairBlock, wsum, sgn]; ring

/-! ## `|D| ≤ 3N` -/

theorem tripleBlock_absD {N s v : ℕ} (h : s + v ≤ N) : |wsum 0 (tripleBlock s v)| ≤ 3 * N := by
  rw [tripleBlock_D, abs_le]; constructor <;> omega

theorem tripleBlock'_absD {N s v : ℕ} (h : s + v ≤ N) : |wsum 0 (tripleBlock' s v)| ≤ 3 * N := by
  rw [tripleBlock'_D, abs_le]; constructor <;> omega

theorem fiveBlock_absD {N s v x : ℕ} (h : s + v + 4 ≤ N) (hx : x + 4 ≤ N) :
    |wsum 0 (fiveBlock s v x)| ≤ 3 * N := by
  rw [fiveBlock_D, abs_le]; constructor <;> omega

theorem six1_absD {N y : ℕ} (h : y ≤ N) : |wsum 0 (six1 y)| ≤ 3 * N := by
  rw [six1_D, abs_le]; constructor <;> omega

theorem six3_absD {N y : ℕ} (h : y ≤ N) : |wsum 0 (six3 y)| ≤ 3 * N := by
  rw [six3_D, abs_le]; constructor <;> omega

theorem pairBlock_absD {N d x y : ℕ} (hx : x + d ≤ N) (hy : y + d ≤ N) :
    |wsum 0 (pairBlock d x y)| ≤ 3 * N := by
  rw [pairBlock_D, abs_le]; constructor <;> omega

theorem windowQuadA_absD {N w : ℕ} (h : 2 ≤ N) : |wsum 0 (windowQuadA w)| ≤ 3 * N := by
  rw [windowQuadA_D, abs_le]; constructor <;> omega

theorem windowQuadB_absD {N w : ℕ} (hw : 1 ≤ w) (h : 1 ≤ N) : |wsum 0 (windowQuadB w)| ≤ 3 * N := by
  rw [windowQuadB_D hw, abs_le]; constructor <;> omega

/-- the 1-triple `{1, N−2 ‖ N−1}` of class `n ≡ 2 (mod 8)` -/
theorem oneTriple_absD {N : ℕ} (h : 3 ≤ N) : |wsum 0 (tripleBlock 1 (N - 2))| ≤ 3 * N := by
  rw [tripleBlock_D, abs_le]; constructor <;> push_cast [Nat.cast_sub (by omega : 2 ≤ N)] <;> omega

theorem oneTriple_D {N : ℕ} (h : 3 ≤ N) : wsum 0 (tripleBlock 1 (N - 2)) = (N : ℤ) - 3 := by
  rw [tripleBlock_D]; push_cast [Nat.cast_sub (by omega : 2 ≤ N)]; ring

/-- the AP quad (bank element) -/
theorem apBlock_absD {N x : ℕ} (h : x + 6 ≤ N) : |wsum 0 (apBlock x)| ≤ 3 * N :=
  pairBlock_absD (by omega) (by omega)

end PowerProducts.TileFrame
