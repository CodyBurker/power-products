import LN.Balance

/-!
# The foursome principle (agent K, adjustment 6: "coin grid")

Foundational identities of the coin-grid lead, in the conventions of the verified frame
(`ssum`, `wsum`, `flipB` of `LN/TileFrame.lean`, `LN/Balance.lean`).

* `lin b c i`: the block `b` with its `j`-th exponent raised by `c_j · i` (a family that is
  linear in `i`).
* `ssum_lin`, `wsum_lin`: signed sum and torque of `lin b c i` are affine in `i`.
* `foursome`: if the slopes have signed sum 0, then with `b` every `lin b c i` is a tile, and the
  torques of the members `0, 1, 2, 3` cancel with the signs `+ − − +` (members 1, 2 turned over).
* `pair_const`: if moreover the slopes have torque 0, two members cancel with the signs `+ −`.
* the three coin identities: `tri` (2 + 2 = 4), `five` (2 + 2 + 2 = 2 + 4), `six`
  (a V-domino against two O-dominoes), their zero sums and the exact cancellations
  `tri_four`, `tri_pair`, `five_four`, `six_four`, `six_pair`.
* `mid_pair`: one coin and the doubles of its two middle members make two triples that cancel.
* the seam: `six0` (the bottom six, torque 0), `fourSq` (`4^2`, excess 4) and `purse`
  (two coins in the orders 6 and −10 pay it), `trim_valid` (`(q²)^e = q^(2e)`), `five_tilt`.

Nothing here is used by the verified proofs; this file is checked alone
(`lake env lean research/beautiful/k6/lean/Foursome.lean` in a tree where `LN` is built).
-/

namespace PowerProducts.TileFrame.K6

open PowerProducts PowerProducts.TileFrame

/-- the block `b` with the `j`-th exponent raised by `c_j * i` -/
def lin : List (ℕ × Bool) → List ℕ → ℕ → List (ℕ × Bool)
  | (e, s) :: b, k :: c, i => (e + k * i, s) :: lin b c i
  | _, _, _ => []

/-- the slopes with the signs of the block -/
def slopes : List (ℕ × Bool) → List ℕ → List (ℕ × Bool)
  | (_, s) :: b, k :: c => (k, s) :: slopes b c
  | _, _ => []

theorem ssum_lin : ∀ (b : List (ℕ × Bool)) (c : List ℕ), b.length = c.length → ∀ i : ℕ,
    ssum (lin b c i) = ssum b + i * ssum (slopes b c)
  | [], [], _, i => by simp [lin, slopes, ssum]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (e, s) :: b, k :: c, h, i => by
      have ih := ssum_lin b c (by simpa using h) i
      simp only [lin, slopes, ssum, ih]
      cases s <;> simp [sgn] <;> ring

theorem wsum_lin : ∀ (b : List (ℕ × Bool)) (c : List ℕ), b.length = c.length → ∀ j i : ℕ,
    wsum j (lin b c i) = wsum j b + i * wsum j (slopes b c)
  | [], [], _, j, i => by simp [lin, slopes, wsum]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (e, s) :: b, k :: c, h, j, i => by
      have ih := wsum_lin b c (by simpa using h) (j + 1) i
      simp only [lin, slopes, wsum, ih]
      cases s <;> simp [sgn] <;> ring

theorem lin_exps : ∀ (b : List (ℕ × Bool)) (c : List ℕ), b.length = c.length → ∀ i : ℕ,
    (lin b c i).map Prod.fst = List.zipWith (fun e k => e + k * i) (b.map Prod.fst) c
  | [], [], _, _ => by simp [lin]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (e, s) :: b, k :: c, h, i => by
      have ih := lin_exps b c (by simpa using h) i
      simp [lin, ih]

/-- **The foursome principle.** A zero-sum block moved along slopes of signed sum 0 stays a tile,
and the torques of four consecutive members cancel with the signs `+ − − +`. -/
theorem foursome (b : List (ℕ × Bool)) (c : List ℕ) (h : b.length = c.length)
    (hb : ssum b = 0) (hc : ssum (slopes b c) = 0) :
    (∀ i, ssum (lin b c i) = 0) ∧
    wsum 0 (lin b c 0) + wsum 0 (flipB (lin b c 1)) + wsum 0 (flipB (lin b c 2)) +
      wsum 0 (lin b c 3) = 0 := by
  refine ⟨fun i => by rw [ssum_lin b c h, hb, hc]; ring, ?_⟩
  rw [wsum_flipB, wsum_flipB, wsum_lin b c h, wsum_lin b c h, wsum_lin b c h, wsum_lin b c h]
  push_cast; ring

/-- the same for any four members in arithmetic progression of indices `i, i+d, i+2d, i+3d` -/
theorem foursome_at (b : List (ℕ × Bool)) (c : List ℕ) (h : b.length = c.length) (i d : ℕ) :
    wsum 0 (lin b c i) + wsum 0 (flipB (lin b c (i + d))) + wsum 0 (flipB (lin b c (i + 2 * d))) +
      wsum 0 (lin b c (i + 3 * d)) = 0 := by
  rw [wsum_flipB, wsum_flipB, wsum_lin b c h, wsum_lin b c h, wsum_lin b c h, wsum_lin b c h]
  push_cast; ring

/-- If the slopes have torque 0 the torque is constant, and two members cancel with `+ −`. -/
theorem pair_const (b : List (ℕ × Bool)) (c : List ℕ) (h : b.length = c.length)
    (hc : wsum 0 (slopes b c) = 0) (i j : ℕ) :
    wsum 0 (lin b c i) + wsum 0 (flipB (lin b c j)) = 0 := by
  rw [wsum_flipB, wsum_lin b c h, wsum_lin b c h, hc]; ring

/-! ## The three coin identities -/

/-- triple `{x, y ‖ x + y}` in the order `x+, (x+y)−, y+` ("2 + 2 = 4") -/
def tri (x y : ℕ) : List (ℕ × Bool) := [(x, true), (x + y, false), (y, true)]

theorem tri_ssum (x y : ℕ) : ssum (tri x y) = 0 := by simp [tri, ssum, sgn]

theorem tri_D (x y : ℕ) : wsum 0 (tri x y) = (y : ℤ) - x := by
  simp [tri, wsum, sgn]; ring

/-- member `i` of the foursome of triples made from the coins at `x`, `y` and the V-coin at
`x + y`: exponents `x + 2i`, `y + 2i`, `x + y + 4i` -/
theorem tri_member (x y i : ℕ) : tri (x + 2 * i) (y + 2 * i) =
    [(x + 2 * i, true), (x + y + 4 * i, false), (y + 2 * i, true)] := by
  simp only [tri]; congr 2; ring_nf

/-- two triples of a slide cancel (the torque `y − x` is constant) -/
theorem tri_pair (x y i j : ℕ) :
    wsum 0 (tri (x + 2 * i) (y + 2 * i)) + wsum 0 (flipB (tri (x + 2 * j) (y + 2 * j))) = 0 := by
  rw [wsum_flipB, tri_D, tri_D]; push_cast; ring

/-- the four triples of two O-coins and one V-coin cancel with `+ − − +` -/
theorem tri_four (x y : ℕ) :
    wsum 0 (tri x y) + wsum 0 (flipB (tri (x + 2) (y + 2))) + wsum 0 (flipB (tri (x + 4) (y + 4))) +
      wsum 0 (tri (x + 6) (y + 6)) = 0 := by
  simp only [wsum_flipB, tri_D]; push_cast; ring

/-- five `{a, b, c ‖ d, w}`, `a + b + c = d + w` ("2 + 2 + 2 = 2 + 4"), order `a+, d−, b+, w−, c+` -/
def five (a b c d w : ℕ) : List (ℕ × Bool) :=
  [(a, true), (d, false), (b, true), (w, false), (c, true)]

theorem five_ssum (a b c d w : ℕ) (h : a + b + c = d + w) : ssum (five a b c d w) = 0 := by
  simp only [five, ssum, sgn]; push_cast
  have : (a : ℤ) + b + c = d + w := by exact_mod_cast h
  simp; linarith

theorem five_D (a b c d w : ℕ) :
    wsum 0 (five a b c d w) = -(d : ℤ) + 2 * b - 3 * w + 4 * c := by
  simp [five, wsum, sgn]; ring

/-- the four fives of four O-coins `a, b, c, d` and one V-coin `w` cancel with `+ − − +` -/
theorem five_four (a b c d w : ℕ) :
    wsum 0 (five a b c d w) + wsum 0 (flipB (five (a + 2) (b + 2) (c + 2) (d + 2) (w + 4))) +
      wsum 0 (flipB (five (a + 4) (b + 4) (c + 4) (d + 4) (w + 8))) +
      wsum 0 (five (a + 6) (b + 6) (c + 6) (d + 6) (w + 12)) = 0 := by
  simp only [wsum_flipB, five_D]; push_cast; ring

theorem five_four_ssum (a b c d w i : ℕ) (h : a + b + c = d + w) :
    ssum (five (a + 2 * i) (b + 2 * i) (c + 2 * i) (d + 2 * i) (w + 4 * i)) = 0 :=
  five_ssum _ _ _ _ _ (by omega)

/-- six: the V-domino `{w, w+4}` against the O-dominoes `{x, x+2}`, `{y, y+2}`;
order `w−, (w+4)+, (x+2)−, x+, (y+2)−, y+` -/
def six (w x y : ℕ) : List (ℕ × Bool) :=
  [(w, false), (w + 4, true), (x + 2, false), (x, true), (y + 2, false), (y, true)]

theorem six_ssum (w x y : ℕ) : ssum (six w x y) = 0 := by
  simp [six, ssum, sgn]

theorem six_D (w x y : ℕ) : wsum 0 (six w x y) = (w : ℤ) + x + y - 8 := by
  simp [six, wsum, sgn]; ring

/-- two sixes cancel when the V-domino goes up by 8 and the two O-dominoes go down by 4:
one V-coin `{w, …, w+12}` and two O-coins `{x, …, x+6}`, `{y, …, y+6}` make a balanced pair -/
theorem six_pair (w x y : ℕ) :
    wsum 0 (six w (x + 4) (y + 4)) + wsum 0 (flipB (six (w + 8) x y)) = 0 := by
  simp only [wsum_flipB, six_D]; push_cast; ring

/-- four sixes on the V-dominoes `w + 8i` and the O-dominoes `x + 8i`, `y + 8i` (`i < 4`)
cancel with `+ − − +` -/
theorem six_four (w x y : ℕ) :
    wsum 0 (six w x y) + wsum 0 (flipB (six (w + 8) (x + 8) (y + 8))) +
      wsum 0 (flipB (six (w + 16) (x + 16) (y + 16))) + wsum 0 (six (w + 24) (x + 24) (y + 24)) = 0 := by
  simp only [wsum_flipB, six_D]; push_cast; ring

/-- the coin `{x, x+2, x+4, x+6}` in the order of torque 0 (`q0` of `apOrders`) -/
def coin0 (x : ℕ) : List (ℕ × Bool) := [(x + 2, false), (x, true), (x + 6, true), (x + 4, false)]

theorem coin0_ssum (x : ℕ) : ssum (coin0 x) = 0 := by simp [coin0, ssum, sgn]; ring

theorem coin0_D (x : ℕ) : wsum 0 (coin0 x) = 0 := by simp [coin0, wsum, sgn]; ring

/-- one coin and the doubles of its two middle members: two triples
`x + (x+4) = 2(x+2)`, `(x+2) + (x+6) = 2(x+4)` that cancel -/
theorem mid_pair (x : ℕ) :
    tri x (x + 4) = [(x, true), (2 * (x + 2), false), (x + 4, true)] ∧
    tri (x + 2) (x + 6) = [(x + 2, true), (2 * (x + 4), false), (x + 6, true)] ∧
    wsum 0 (tri x (x + 4)) + wsum 0 (flipB (tri (x + 2) (x + 6))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [tri]; congr 2; ring_nf
  · simp only [tri]; congr 2; ring_nf
  · rw [wsum_flipB, tri_D, tri_D]; push_cast; ring

/-- the diagonal piece `(q²)^e = q^(2e)` is `Piece.square` (valid, excess 0) for every `q`, also
when `q²` is a base of the board: it takes one member `e` of the O-ladder and its double `2e`
of the V-ladder out of the tiling -/
theorem trim_valid (q e : ℕ) : (Piece.square q e).Valid ∧ (Piece.square q e).excess = 0 :=
  ⟨Piece.square_valid q e, Piece.square_excess q e⟩

/-! ## The seam: the bottom six, the class-2 piece, the tilted coins -/

/-- the bottom six: the coin `{x, …, x+6}` with the doubles `2x`, `2x+4` of its first two
members, `{x+4, x, 2x+4 ‖ x+2, x+6, 2x}`, in the order
`(x+4)+, (x+2)−, x+, (x+6)−, (2x)−, (2x+4)+` -/
def six0 (x : ℕ) : List (ℕ × Bool) :=
  [(x + 4, true), (x + 2, false), (x, true), (x + 6, false), (2 * x, false), (2 * x + 4, true)]

theorem six0_ssum (x : ℕ) : ssum (six0 x) = 0 := by
  simp [six0, ssum, sgn]; ring

/-- the bottom six has torque 0: a single six that needs no partner -/
theorem six0_D (x : ℕ) : wsum 0 (six0 x) = 0 := by
  simp [six0, wsum, sgn]; ring

/-- the piece `4^2` (the number 2 as the exponent of the cell 4, class `n ≡ 2 mod 4`):
valid with excess 4 (`4² = 2⁴`) -/
def fourSq : Piece := ⟨[(4, 2)], [], 0, 4⟩

theorem fourSq_valid : fourSq.Valid := by
  simp [fourSq, Piece.Valid, prodPow]

theorem fourSq_excess : fourSq.excess = 4 := by simp [fourSq, Piece.excess]

/-- the coin in the orders of torque 6 and −10 (`q6` and the turned `q10` of `apOrders`):
together they pay the excess 4 of `fourSq` -/
def coin6 (x : ℕ) : List (ℕ × Bool) := [(x + 4, false), (x, true), (x + 6, true), (x + 2, false)]
def coin10' (y : ℕ) : List (ℕ × Bool) := [(y, false), (y + 4, true), (y + 2, true), (y + 6, false)]

theorem coin6_ssum (x : ℕ) : ssum (coin6 x) = 0 := by simp [coin6, ssum, sgn]; ring
theorem coin10'_ssum (y : ℕ) : ssum (coin10' y) = 0 := by simp [coin10', ssum, sgn]; ring

theorem purse (x y : ℕ) : wsum 0 (coin6 x) + wsum 0 (coin10' y) + fourSq.excess = 0 := by
  simp [coin6, coin10', wsum, sgn, fourSq_excess]; ring

/-- a five from one coin and the double of its first member, `{x, x+2, x+4 ‖ x+6, 2x}`, and the
next coin in a tilted order cancel (found by `scripts/molecule.py`; not used by the builder:
it would shift the two ladders by an odd amount against each other) -/
theorem five_tilt (x : ℕ) :
    ssum [(x, true), (x + 6, false), (2 * x, false), (x + 4, true), (x + 2, true)] = 0 ∧
    ssum [(x + 8, true), (x + 12, false), (x + 14, true), (x + 10, false)] = 0 ∧
    wsum 0 [(x, true), (x + 6, false), (2 * x, false), (x + 4, true), (x + 2, true)] +
      wsum 0 [(x + 8, true), (x + 12, false), (x + 14, true), (x + 10, false)] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ssum, wsum, sgn] <;> ring

/-- the fives as a linear family, as an instance of `foursome` -/
theorem five_lin (a b c d w : ℕ) (h : a + b + c = d + w) :
    (∀ i, ssum (lin (five a b c d w) [2, 2, 2, 4, 2] i) = 0) ∧
    wsum 0 (lin (five a b c d w) [2, 2, 2, 4, 2] 0) +
      wsum 0 (flipB (lin (five a b c d w) [2, 2, 2, 4, 2] 1)) +
      wsum 0 (flipB (lin (five a b c d w) [2, 2, 2, 4, 2] 2)) +
      wsum 0 (lin (five a b c d w) [2, 2, 2, 4, 2] 3) = 0 :=
  foursome _ _ rfl (five_ssum a b c d w h) (by simp [five, slopes, ssum, sgn])

end PowerProducts.TileFrame.K6

open PowerProducts.TileFrame.K6 in
#print axioms foursome
open PowerProducts.TileFrame.K6 in
#print axioms foursome_at
open PowerProducts.TileFrame.K6 in
#print axioms pair_const
open PowerProducts.TileFrame.K6 in
#print axioms tri_four
open PowerProducts.TileFrame.K6 in
#print axioms tri_pair
open PowerProducts.TileFrame.K6 in
#print axioms five_four
open PowerProducts.TileFrame.K6 in
#print axioms five_four_ssum
open PowerProducts.TileFrame.K6 in
#print axioms six_pair
open PowerProducts.TileFrame.K6 in
#print axioms six_four
open PowerProducts.TileFrame.K6 in
#print axioms mid_pair
open PowerProducts.TileFrame.K6 in
#print axioms five_lin
open PowerProducts.TileFrame.K6 in
#print axioms coin0_D
open PowerProducts.TileFrame.K6 in
#print axioms trim_valid
open PowerProducts.TileFrame.K6 in
#print axioms six0_D
open PowerProducts.TileFrame.K6 in
#print axioms six0_ssum
open PowerProducts.TileFrame.K6 in
#print axioms fourSq_valid
open PowerProducts.TileFrame.K6 in
#print axioms purse
open PowerProducts.TileFrame.K6 in
#print axioms five_tilt
