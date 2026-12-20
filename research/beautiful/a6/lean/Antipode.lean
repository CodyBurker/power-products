import LN.TileFrame

/-!
# A6 — foundational identities of the ANTIPODE candidate (Agent A, adjustment 6)

Everything here is elementary and kernel-checked on top of `LN/TileFrame.lean` (`ssum`, `wsum`).
It is NOT a proof of the conjecture: it fixes the local facts on which the candidate rests.

* `antipode_diff`     : pairing consecutive odd numbers from the outside in, the differences are
                         `4(P - i) - 2`: every number `≡ 2 (mod 4)` up to the largest, each once.
* `ssum_append`, `ssum_neg`, `tile_of_pieces` : two pieces with the same signed sum, on opposite
                         sides, form a zero-sum tile.
* `pair_piece`, `loaded_piece` : the pair `{x, x̄}` and the loaded pair `{2x, x̄ ‖ x}` both have
                         signed sum `x + x̄`.
* `flip_double`       : in any tile, `(+y) → (−y, +2y)` conserves the signed sum.
* tile forms with their torques: `diag_*`, `quad_*`, `five_*`, `six_*`, `minimal_*`, `echo_*`.
* `antipodePairs_perm`, `antipodePairs_sum`, `antipodePairs_diff`, `diagonal_tile`,
  `tiles_of_two_pairs` : the pairing of a whole run: every element exactly once, all sums equal,
                         differences `4P-2, …, 6, 2` each once; every pair with its difference is a
                         triple; any two pairs give a quad, a five and a six.
* `flip_pay`, `pay_double`, `pay_neighbours`, `fat_piece`, `seven_ssum` : the general flip
                         (an entry changes sides if something worth twice it takes its old side) and
                         the seven of the variant ANTIPODE-7.
-/

namespace PowerProducts.A6

open PowerProducts.TileFrame

/-- Antipodal differences: with `o_j = o + 2j` (`j < 2P`), the pair `{o_i, o_(2P-1-i)}` has
difference `4(P - i) - 2`. -/
theorem antipode_diff (o P i : ℕ) (h : i < P) :
    ((o + 2 * (2 * P - 1 - i) : ℕ) : ℤ) - ((o + 2 * i : ℕ) : ℤ) = 4 * ((P : ℤ) - i) - 2 := by
  omega

/-- ... and the same sum `2o + 2(2P-1)` for every pair. -/
theorem antipode_sum (o P i : ℕ) (h : i < P) :
    (o + 2 * (2 * P - 1 - i)) + (o + 2 * i) = 2 * o + 2 * (2 * P - 1) := by
  omega

theorem ssum_append (a b : List (ℕ × Bool)) : ssum (a ++ b) = ssum a + ssum b := by
  induction a with
  | nil => simp [ssum]
  | cons p a ih => obtain ⟨e, s⟩ := p; simp [ssum, ih, add_assoc]

/-- all entries moved to the other side -/
def neg (a : List (ℕ × Bool)) : List (ℕ × Bool) := a.map (fun p => (p.1, !p.2))

theorem ssum_neg (a : List (ℕ × Bool)) : ssum (neg a) = - ssum a := by
  induction a with
  | nil => simp [neg, ssum]
  | cons p a ih =>
      obtain ⟨e, s⟩ := p
      have ih' : ssum (List.map (fun p : ℕ × Bool => (p.1, !p.2)) a) = - ssum a := ih
      cases s <;> simp [neg, ssum, sgn, ih'] <;> ring

/-- **Pieces.** Two pieces with the same signed sum, put on opposite sides, form a zero-sum
tile. -/
theorem tile_of_pieces (a b : List (ℕ × Bool)) (h : ssum a = ssum b) :
    ssum (a ++ neg b) = 0 := by
  rw [ssum_append, ssum_neg, h]; ring

/-- the antipodal pair is a piece of sum `x + x̄` -/
theorem pair_piece (x xb : ℕ) : ssum [(x, true), (xb, true)] = (x : ℤ) + xb := by
  simp [ssum, sgn]

/-- the loaded pair `{2x, x̄ ‖ x}` is a piece of the same sum -/
theorem loaded_piece (x xb : ℕ) :
    ssum [(2 * x, true), (xb, true), (x, false)] = (x : ℤ) + xb := by
  simp [ssum, sgn]; ring

/-- **Flip-and-double**: in any list, `(y, s)` may be replaced by `(2y, s), (y, !s)`. -/
theorem flip_double (y : ℕ) (s : Bool) (es : List (ℕ × Bool)) :
    ssum ((2 * y, s) :: (y, !s) :: es) = ssum ((y, s) :: es) := by
  cases s <;> simp [ssum, sgn] <;> ring

/-! ## The tile forms used by `scripts/antipode.py`, with their torques -/

/-- diagonal triple `{x, v ‖ x̄}`, `x + v = x̄` -/
theorem diag_ssum (x xb v : ℕ) (h : x + v = xb) :
    ssum [(x, true), (xb, false), (v, true)] = 0 := by
  simp [ssum, sgn]; omega

theorem diag_D (x xb v : ℕ) (h : x + v = xb) :
    wsum 0 [(x, true), (xb, false), (v, true)] = (v : ℤ) - x := by
  simp [wsum, sgn]; omega

/-- the other order of the same triple (parity switch): torque `v + 2x` -/
theorem diag_D' (x xb v : ℕ) :
    wsum 0 [(xb, false), (v, true), (x, true)] = (v : ℤ) + 2 * x := by
  simp [wsum, sgn]

/-- quad of two antipodal pairs -/
theorem quad_ssum (x xb y yb : ℕ) (h : x + xb = y + yb) :
    ssum [(x, true), (y, false), (yb, false), (xb, true)] = 0 := by
  simp [ssum, sgn]; omega

theorem quad_D (x xb y yb : ℕ) (h : x + xb = y + yb) :
    wsum 0 [(x, true), (y, false), (yb, false), (xb, true)] = (xb : ℤ) - x + ((y : ℤ) - x) := by
  simp [wsum, sgn]; omega

/-- five = loaded pair against a pair -/
theorem five_ssum (x xb y yb : ℕ) (h : x + xb = y + yb) :
    ssum [(xb, true), (yb, false), (y, false), (2 * x, true), (x, false)] = 0 := by
  simp [ssum, sgn]; omega

/-- six = loaded pair against a loaded pair -/
theorem six_ssum (x xb y yb : ℕ) (h : x + xb = y + yb) :
    ssum [(x, false), (2 * x, true), (yb, false), (xb, true), (2 * y, false), (y, true)] = 0 := by
  simp [ssum, sgn]; omega

/-- minimal triple `{r-2, r+2 ‖ 2r}` (written with `xl + xr = v`), torque `xr - xl` -/
theorem minimal_ssum (xl xr v : ℕ) (h : xl + xr = v) :
    ssum [(xl, true), (v, false), (xr, true)] = 0 := by
  simp [ssum, sgn]; omega

theorem minimal_D (xl xr v : ℕ) (h : xl + xr = v) :
    wsum 0 [(xl, true), (v, false), (xr, true)] = (xr : ℤ) - xl := by
  simp [wsum, sgn]; omega

/-- echo quad: two odd exponents 4 apart against a V-domino (also the square's quad) -/
theorem echo_ssum (B w : ℕ) :
    ssum [(B + 4, true), (B, false), (w + 4, false), (w, true)] = 0 := by
  simp [ssum, sgn]; ring

/-- the widows of a minimal triple are 4 apart: if `xl + A = xr + B` (same antipodal sum) and
`xr = xl + 4` then `A = B + 4`. -/
theorem widows_apart (xl xr A B : ℕ) (h : xl + A = xr + B) (h4 : xr = xl + 4) : A = B + 4 := by
  omega

/-! ## The antipodal pairing as a whole: exactly once, equal sums, the differences -/

/-- the antipodal pairs of the run `o, o+2, …, o+2(2P-1)`, from the outside in -/
def antipodePairs : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | o, P + 1 => (o, o + 2 * (2 * P + 1)) :: antipodePairs (o + 2) P

/-- the run of `len` consecutive odd (or even) numbers from `o` in steps of 2 -/
def run2 (o len : ℕ) : List ℕ := (List.range len).map fun j => o + 2 * j

theorem run2_succ_succ (o len : ℕ) :
    run2 o (len + 2) = o :: (run2 (o + 2) len ++ [o + 2 * (len + 1)]) := by
  unfold run2
  rw [List.range_succ, List.map_append, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.map_nil, List.cons_append, Nat.mul_zero, Nat.add_zero]
  congr 2
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  omega

/-- **Exactly once.** The antipodal pairs use every element of the run exactly once. -/
theorem antipodePairs_perm (o P : ℕ) :
    ((antipodePairs o P).flatMap fun p => [p.1, p.2]).Perm (run2 o (2 * P)) := by
  induction P generalizing o with
  | zero => simp [antipodePairs, run2]
  | succ P ih =>
      have h2 : 2 * (P + 1) = 2 * P + 2 := by ring
      rw [h2, run2_succ_succ]
      simp only [antipodePairs, List.flatMap_cons, List.cons_append, List.nil_append]
      refine List.Perm.cons _ ?_
      have h := (List.perm_append_singleton (o + 2 * (2 * P + 1)) (run2 (o + 2) (2 * P))).symm
      exact (List.Perm.cons _ (ih (o + 2))).trans h

/-- **Equal sums.** Every antipodal pair has the sum `2o + 2(2P-1)` (written without
subtraction). -/
theorem antipodePairs_sum (o P : ℕ) :
    ∀ p ∈ antipodePairs o P, p.1 + p.2 + 2 = 2 * o + 4 * P := by
  induction P generalizing o with
  | zero => simp [antipodePairs]
  | succ P ih =>
      intro p hp
      simp only [antipodePairs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only; omega
      · have := ih (o + 2) p hp; omega

/-- **The diagonal.** The differences of the antipodal pairs are `4P-2, 4P-6, …, 6, 2`:
every number `≡ 2 (mod 4)` below `4P`, each exactly once. -/
theorem antipodePairs_diff (o P : ℕ) :
    (antipodePairs o P).map (fun p => p.2 - p.1) = (List.range P).reverse.map fun i => 4 * i + 2 := by
  induction P generalizing o with
  | zero => simp [antipodePairs]
  | succ P ih =>
      rw [List.range_succ, List.reverse_append]
      simp only [antipodePairs, List.map_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      rw [ih (o + 2)]
      congr 1
      omega

/-- lower element first -/
theorem antipodePairs_le (o P : ℕ) : ∀ p ∈ antipodePairs o P, p.1 ≤ p.2 := by
  induction P generalizing o with
  | zero => simp [antipodePairs]
  | succ P ih =>
      intro p hp
      simp only [antipodePairs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only; omega
      · exact ih (o + 2) p hp

/-- every pair with its own difference is a zero-sum triple (the diagonal triples, when the
difference is an even exponent) -/
theorem diagonal_tile (o P : ℕ) :
    ∀ p ∈ antipodePairs o P, ssum [(p.1, true), (p.2, false), (p.2 - p.1, true)] = 0 := by
  intro p hp
  exact diag_ssum p.1 p.2 (p.2 - p.1) (by have := antipodePairs_le o P p hp; omega)

/-- any two antipodal pairs form a quad, a five (first pair loaded) and a six (both loaded) -/
theorem tiles_of_two_pairs (o P : ℕ) (p q : ℕ × ℕ) (hp : p ∈ antipodePairs o P)
    (hq : q ∈ antipodePairs o P) :
    ssum [(p.1, true), (q.1, false), (q.2, false), (p.2, true)] = 0 ∧
    ssum [(p.2, true), (q.2, false), (q.1, false), (2 * p.1, true), (p.1, false)] = 0 ∧
    ssum [(p.1, false), (2 * p.1, true), (q.2, false), (p.2, true), (2 * q.1, false), (q.1, true)]
      = 0 := by
  have h : p.1 + p.2 = q.1 + q.2 := by
    have := antipodePairs_sum o P p hp
    have := antipodePairs_sum o P q hq
    omega
  exact ⟨quad_ssum _ _ _ _ h, five_ssum _ _ _ _ h, six_ssum _ _ _ _ h⟩

/-! ## The general flip, and sevens (variant ANTIPODE-7, `scripts/antipode7.py`) -/

/-- **Flip.** An entry `(y, s)` may change sides if a list `p` worth `2y` takes its old side. -/
theorem flip_pay (y : ℕ) (s : Bool) (p es : List (ℕ × Bool)) (hp : ssum p = 2 * sgn s y) :
    ssum ((y, !s) :: (p ++ es)) = ssum ((y, s) :: es) := by
  rw [ssum, ssum, ssum_append, hp]
  cases s <;> simp [sgn] <;> ring

/-- a small exponent is paid by its double ... -/
theorem pay_double (y : ℕ) (s : Bool) : ssum [(2 * y, s)] = 2 * sgn s y := by
  cases s <;> simp [ssum, sgn]

/-- ... and a double by its two neighbours (`v = w + 4` between `w` and `w + 8`). -/
theorem pay_neighbours (w : ℕ) (s : Bool) :
    ssum [(w, s), (w + 8, s)] = 2 * sgn s (w + 4) := by
  cases s <;> simp [ssum, sgn] <;> ring

/-- the fat loaded pair `{2(x-2), 2(x+2), x̄ ‖ 2x, x}` (written from `t = x - 2`) is again a piece
of sum `x + x̄` -/
theorem fat_piece (t xb : ℕ) :
    ssum [(2 * t, true), (2 * (t + 4), true), (xb, true), (2 * (t + 2), false), (t + 2, false)]
      = ((t + 2 : ℕ) : ℤ) + xb := by
  simp [ssum, sgn]; ring

/-- seven = fat loaded pair of `x = t + 2` against the pair of `y = t + 4`, in the order used by
the builder -/
theorem seven_ssum (t xb yb : ℕ) (h : (t + 2) + xb = (t + 4) + yb) :
    ssum [(2 * t, true), (t + 2, false), (2 * (t + 2), false), (xb, true), (yb, false),
          (t + 4, false), (2 * (t + 4), true)] = 0 := by
  simp [ssum, sgn]; omega

end PowerProducts.A6

#print axioms PowerProducts.A6.antipode_diff
#print axioms PowerProducts.A6.tile_of_pieces
#print axioms PowerProducts.A6.flip_double
#print axioms PowerProducts.A6.five_ssum
#print axioms PowerProducts.A6.six_ssum
#print axioms PowerProducts.A6.echo_ssum

#print axioms PowerProducts.A6.flip_pay
#print axioms PowerProducts.A6.seven_ssum
#print axioms PowerProducts.A6.antipodePairs_perm
#print axioms PowerProducts.A6.antipodePairs_diff
#print axioms PowerProducts.A6.tiles_of_two_pairs
#print axioms PowerProducts.A6.diagonal_tile
