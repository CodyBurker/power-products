import LN.Counting
import LN.Balance

/-!
# C6 — the fine weight on the cells 1, 2, 4, 8 (Agent C, adjustment 6, item 1 of the second brief)

Column 1 needs no zero sums, so it can also *weigh*: an exponent `e` on the cell `2^j` moves the
exponent of 2 by `j * e` and nothing else. Four exponents `v - 1, v, v + 1, v + 3` on the cells
1, 2, 4, 8 — two on one side on the cells 2 and 4, one on the other side on the cell 8, the fourth on
the cell 1 — give `a + 2 b - 3 c`, and these values are **all integers from −11 to 11**
(`fine_weight`). So the scale may stop at any residual of absolute value ≤ 11, odd or even
(`balance_blocks_residual`): no bank with adjustable coins and no change of order for parity.

Also here: `crumbs_count`, the count identity behind "the leftovers fit column 1".
Kernel-checked; no `sorry`.
-/

namespace PowerProducts.C6F

open PowerProducts PowerProducts.TileFrame

/-- as in `C6Gadgets.lean` (repeated here: the files of this directory are checked one by one):
a leftover exponent `e` alone on the cell `2^j` of column 1 -/
def crumbPiece (j e : ℕ) : Piece := ⟨[(2 ^ j, e)], [], 0, j * e⟩

theorem crumbPiece_valid (j e : ℕ) : (crumbPiece j e).Valid := by
  simp [crumbPiece, Piece.Valid, ← pow_mul]

@[simp] theorem crumbPiece_excess (j e : ℕ) : (crumbPiece j e).excess = (j : ℤ) * e := by
  simp [crumbPiece, Piece.excess]

/-- the same piece on the other side of the equation -/
def crumbPiece' (j e : ℕ) : Piece := ⟨[], [(2 ^ j, e)], j * e, 0⟩

theorem crumbPiece'_valid (j e : ℕ) : (crumbPiece' j e).Valid := by
  simp [crumbPiece', Piece.Valid, ← pow_mul]

@[simp] theorem crumbPiece'_excess (j e : ℕ) : (crumbPiece' j e).excess = -((j : ℤ) * e) := by
  simp [crumbPiece', Piece.excess]

/-- Every integer `R` with `|R| ≤ 11` is `±(a + 2 b − 3 c)` for an arrangement `a, b, c, d` of the
offsets `−1, 0, 1, 3`. -/
theorem fine_offsets (R : ℤ) (hR : |R| ≤ 11) :
    ∃ a b c d : ℤ, [a, b, c, d].Perm [-1, 0, 1, 3] ∧
      (a + 2 * b - 3 * c = R ∨ a + 2 * b - 3 * c = -R) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  interval_cases R
  exacts [
    ⟨0, -1, 3, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 0, 3, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 3, -1, 1, by decide, Or.inr (by norm_num)⟩,
    ⟨-1, 1, 3, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 1, 3, -1, by decide, Or.inl (by norm_num)⟩,
    ⟨3, 0, -1, 1, by decide, Or.inr (by norm_num)⟩,
    ⟨0, -1, 1, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 0, 1, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 3, 1, -1, by decide, Or.inr (by norm_num)⟩,
    ⟨3, -1, 1, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨1, -1, 0, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨3, 0, 1, -1, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 1, 0, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 3, 1, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 3, 1, -1, by decide, Or.inl (by norm_num)⟩,
    ⟨1, 0, -1, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 3, 0, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨3, 0, -1, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨1, 3, 0, -1, by decide, Or.inl (by norm_num)⟩,
    ⟨3, 1, -1, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 3, -1, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨1, 3, -1, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨0, -1, 3, 1, by decide, Or.inr (by norm_num)⟩]

/-- The fine weight: among `v − 1, v, v + 1, v + 3` there are `a, b` for the cells 2, 4 and `c` for
the cell 8 (other side), `d` for the cell 1, with `a + 2 b − 3 c = ±R`, for every `|R| ≤ 11`. -/
theorem fine_weight (v R : ℤ) (hR : |R| ≤ 11) :
    ∃ a b c d : ℤ, [a, b, c, d].Perm [v - 1, v, v + 1, v + 3] ∧
      (a + 2 * b - 3 * c = R ∨ a + 2 * b - 3 * c = -R) := by
  obtain ⟨a, b, c, d, hp, h⟩ := fine_offsets R hR
  refine ⟨v + a, v + b, v + c, v + d, ?_, ?_⟩
  · have := hp.map (fun x => v + x)
    simpa [sub_eq_add_neg] using this
  · rcases h with h | h
    · left; linarith
    · right; linarith

/-- The four pieces of the fine weight: `d` on the cell 1, `a` on the cell 2, `b` on the cell 4
(left side), `c` on the cell 8 (right side). All valid; total excess `a + 2 b − 3 c`. -/
def fineWeight (a b c d : ℕ) : List Piece :=
  [crumbPiece 0 d, crumbPiece 1 a, crumbPiece 2 b, crumbPiece' 3 c]

/-- the same with the two sides exchanged: total excess `−(a + 2 b − 3 c)` -/
def fineWeight' (a b c d : ℕ) : List Piece :=
  [crumbPiece' 0 d, crumbPiece' 1 a, crumbPiece' 2 b, crumbPiece 3 c]

theorem fineWeight_valid (a b c d : ℕ) : ∀ p ∈ fineWeight a b c d, p.Valid := by
  intro p hp
  simp only [fineWeight, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [crumbPiece_valid _ _, crumbPiece_valid _ _, crumbPiece_valid _ _, crumbPiece'_valid _ _]

theorem fineWeight'_valid (a b c d : ℕ) : ∀ p ∈ fineWeight' a b c d, p.Valid := by
  intro p hp
  simp only [fineWeight', List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [crumbPiece'_valid _ _, crumbPiece'_valid _ _, crumbPiece'_valid _ _, crumbPiece_valid _ _]

theorem fineWeight_excess (a b c d : ℕ) :
    ((fineWeight a b c d).map Piece.excess).sum = (a : ℤ) + 2 * b - 3 * c := by
  simp [fineWeight]; ring

theorem fineWeight'_excess (a b c d : ℕ) :
    ((fineWeight' a b c d).map Piece.excess).sum = -((a : ℤ) + 2 * b - 3 * c) := by
  simp [fineWeight']; ring

/-- **The scale without a bank.** If every block's torque is at most `c` plus the torques after it,
the blocks can be turned so that the total, started from a fixed offset `E` (the leftovers that
are not turned), is at most `c` in absolute value. With `c = 11` the fine weight pays the rest:
no parity condition, no coins with several orders. -/
theorem balance_blocks_residual (bs : List (List (ℕ × Bool))) (c E : ℤ)
    (hg : ∀ i (h : i < bs.length), |wsum 0 bs[i]| ≤
      c + ((bs.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : |E| ≤ c + (bs.map fun b => |wsum 0 b|).sum) :
    ∃ bs', List.Forall₂ FlipOf bs bs' ∧ |E + (bs'.map (wsum 0)).sum| ≤ c := by
  set l := bs.map fun b => |wsum 0 b|
  have hl : ∀ i (h : i < l.length), 0 ≤ l[i] ∧ l[i] ≤ c + (l.drop (i + 1)).sum := by
    intro i h
    have h' : i < bs.length := by simpa [l] using h
    refine ⟨by simp [l], ?_⟩
    have := hg i h'
    simpa [l, List.map_drop] using this
  obtain ⟨s, hs1, hs2, hs3⟩ := greedy c l hl E hE
  obtain ⟨bs', hf, hsum⟩ := orient bs s (by simpa [l] using hs1) hs2
  exact ⟨bs', hf, by simpa [hsum, l] using hs3⟩

/-- **Scale and fine weight together.** Under the hypotheses of `balance_blocks_residual` with
`c = 11`, for every `v ≥ 1` the blocks can be turned and the numbers `v − 1, v, v + 1, v + 3` put
on the cells 1, 2, 4, 8 (as `a, b` on 2, 4 and `c` on 8, `d` on 1; `fineWeight` or its mirror
image) so that the exponent of 2 is balanced exactly. -/
theorem balance_fine (bs : List (List (ℕ × Bool))) (E : ℤ) (v : ℕ) (hv : 1 ≤ v)
    (hg : ∀ i (h : i < bs.length), |wsum 0 bs[i]| ≤
      11 + ((bs.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : |E| ≤ 11 + (bs.map fun b => |wsum 0 b|).sum) :
    ∃ (bs' : List (List (ℕ × Bool))) (a b c d : ℕ) (ps : List Piece),
      List.Forall₂ FlipOf bs bs' ∧ [a, b, c, d].Perm [v - 1, v, v + 1, v + 3] ∧
      (ps = fineWeight a b c d ∨ ps = fineWeight' a b c d) ∧
      E + (bs'.map (wsum 0)).sum + (ps.map Piece.excess).sum = 0 := by
  obtain ⟨bs', hf, hR⟩ := balance_blocks_residual bs 11 E hg hE
  set R := E + (bs'.map (wsum 0)).sum
  obtain ⟨a, b, c, d, hp, h⟩ := fine_offsets R hR
  have key : ∀ x : ℤ, x ∈ [a, b, c, d] → -1 ≤ x := by
    intro x hx
    have := hp.subset hx
    simp at this
    rcases this with rfl | rfl | rfl | rfl <;> norm_num
  have ha := key a (by simp); have hb := key b (by simp)
  have hc := key c (by simp); have hd := key d (by simp)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = v + a := ⟨((v : ℤ) + a).toNat, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = v + b := ⟨((v : ℤ) + b).toNat, by omega⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, (C : ℤ) = v + c := ⟨((v : ℤ) + c).toNat, by omega⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = v + d := ⟨((v : ℤ) + d).toNat, by omega⟩
  have hperm : [A, B, C, D].Perm [v - 1, v, v + 1, v + 3] := by
    have h1 := hp.map (fun x : ℤ => ((v : ℤ) + x).toNat)
    have e1 : ((v : ℤ) + -1).toNat = v - 1 := by omega
    have e2 : ((v : ℤ) + 0).toNat = v := by omega
    have e3 : ((v : ℤ) + 1).toNat = v + 1 := by omega
    have e4 : ((v : ℤ) + 3).toNat = v + 3 := by omega
    have f1 : ((v : ℤ) + a).toNat = A := by omega
    have f2 : ((v : ℤ) + b).toNat = B := by omega
    have f3 : ((v : ℤ) + c).toNat = C := by omega
    have f4 : ((v : ℤ) + d).toNat = D := by omega
    simpa [e1, e2, e3, e4, f1, f2, f3, f4] using h1
  by_cases h' : a + 2 * b - 3 * c = R
  · refine ⟨bs', A, B, C, D, fineWeight' A B C D, hf, hperm, Or.inr rfl, ?_⟩
    rw [fineWeight'_excess, hA, hB, hC]
    linarith
  · have h2 : a + 2 * b - 3 * c = -R := by tauto
    refine ⟨bs', A, B, C, D, fineWeight A B C D, hf, hperm, Or.inl rfl, ?_⟩
    rw [fineWeight_excess, hA, hB, hC]
    linarith

/-- **The hinge** (a device for `d = −1` without a square): the number `3r` belongs to the columns
`r` and `3` at once; seven consecutive odd exponents `k, k+2, …, k+12` (`e = k + 6` on `3r`) on
the cells `r, 2r, 3r, 4r, 3, 6, 12`. -/
def hingePiece (r k : ℕ) : Piece :=
  ⟨[(3 * r, k + 6), (2 * r, k), (12, k + 12)], [(r, k + 4), (4 * r, k + 2), (3, k + 10), (6, k + 8)], 0, 12⟩

theorem hingePiece_valid (r k : ℕ) : (hingePiece r k).Valid := by
  have e12 : ∀ m : ℕ, (12 : ℕ) ^ m = 2 ^ (2 * m) * 3 ^ m := fun m => by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from by norm_num, mul_pow, ← pow_mul]
  have e4 : ∀ m : ℕ, (4 * r) ^ m = 2 ^ (2 * m) * r ^ m := fun m => by
    rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, mul_pow, ← pow_mul]
  have e6 : ∀ m : ℕ, (6 : ℕ) ^ m = 2 ^ m * 3 ^ m := fun m => by
    rw [show (6 : ℕ) = 2 * 3 from by norm_num, mul_pow]
  simp only [hingePiece, Piece.Valid, prodPow, List.foldl_cons, List.foldl_nil, one_mul, pow_zero,
    mul_one]
  rw [e12, e4, e6, mul_pow, mul_pow]
  ring

/-- **The count behind the crumbs.** Supply: the `n` exponents are used by `T` exponents of rigid
tiles and gadgets, `4 Q` of quads and `r` leftovers. Demand: the `n` bases are `T` cells of rigid
tiles and gadgets, `4 Q₃` cells for quads in the columns `m ≥ 3`, and the `u` cells of column 1.
Then the leftovers and column 1 agree modulo 4, and if `r ≤ u` the quads fill column 1 exactly. -/
theorem crumbs_count (n T Q Q₃ r u : ℕ) (hs : T + 4 * Q + r = n) (hd : T + 4 * Q₃ + u = n) :
    r % 4 = u % 4 ∧ (r ≤ u → Q = Q₃ + (u - r) / 4) := by
  omega

end PowerProducts.C6F

#print axioms PowerProducts.C6F.fine_weight
#print axioms PowerProducts.C6F.fineWeight_excess
#print axioms PowerProducts.C6F.balance_blocks_residual
#print axioms PowerProducts.C6F.balance_fine
#print axioms PowerProducts.C6F.crumbs_count
#print axioms PowerProducts.C6F.hingePiece_valid
