import LN.Balance

/-!
# Coins + crumbs + change (agent K, adjustment 6): the identities of the combined design

The combination of the coin grid (`Foursome.lean`) with Agent C's free column. Conventions of the
verified frame (`ssum`, `wsum` of `LN/TileFrame.lean`). Checked alone, like `Foursome.lean`.

* `dquad`: two dominoes of one ladder at any distance are a quad of torque `x + 2s − y`
  (the coin is the case `y = x + 2s`, torque 0);
* `triOdd`: the triple in the order `(w, x, y)` has the torque `x + 2y` (the parity switch);
* `triple_note`: a triple that changes side changes the total by twice its torque `y − x`;
* `six_family`: the sixes `six (w + 8j) x y` and `six w (x + 4j) (y + 4j)` have the same torque:
  along the family "V-domino up by 8, O-dominoes down by 4" the torque is constant;
* `five_adjacent`: two neighbouring fives with the signs `+ −` leave the torque 2;
* `coin8`, `coin10`, `coin6`: the coin in its orders of torque 8, 10, 6 (small change).

The crumb itself (one exponent on a cell of column 1, excess `j·e`) is Agent C's `crumbPiece`
(`c6/lean/C6Gadgets.lean`, LEAN there); the frame theorem with an offset is C's
`solution_of_inventory_offset`.
-/

namespace PowerProducts.TileFrame.K6c

open PowerProducts PowerProducts.TileFrame

/-- two dominoes `{x, x+s}`, `{y, y+s}` as a quad -/
def dquad (x y s : ℕ) : List (ℕ × Bool) := [(x + s, false), (x, true), (y + s, true), (y, false)]

theorem dquad_ssum (x y s : ℕ) : ssum (dquad x y s) = 0 := by simp [dquad, ssum, sgn]

theorem dquad_D (x y s : ℕ) : wsum 0 (dquad x y s) = (x : ℤ) + 2 * s - y := by
  simp [dquad, wsum, sgn]; ring

/-- the coin is the domino quad with `y = x + 2s`: torque 0 -/
theorem dquad_coin (x s : ℕ) : wsum 0 (dquad x (x + 2 * s) s) = 0 := by
  simp [dquad, wsum, sgn]; ring

/-- the triple `x + y = w` in the order `(w, x, y)` -/
def triOdd (x y : ℕ) : List (ℕ × Bool) := [(x + y, false), (x, true), (y, true)]

theorem triOdd_ssum (x y : ℕ) : ssum (triOdd x y) = 0 := by simp [triOdd, ssum, sgn]

theorem triOdd_D (x y : ℕ) : wsum 0 (triOdd x y) = (x : ℤ) + 2 * y := by
  simp [triOdd, wsum, sgn]

/-- the triple in the order `(x, w, y)` -/
def tri (x y : ℕ) : List (ℕ × Bool) := [(x, true), (x + y, false), (y, true)]

/-- a note: the triple on the other side changes the total by twice its torque -/
theorem triple_note (x y : ℕ) :
    wsum 0 (tri x y) - wsum 0 (flipB (tri x y)) = 2 * ((y : ℤ) - x) := by
  simp [tri, flipB, wsum, sgn]; ring

/-- the six: a V-domino `{w, w+4}` against two O-dominoes `{x, x+2}`, `{y, y+2}` -/
def six (w x y : ℕ) : List (ℕ × Bool) :=
  [(w, false), (w + 4, true), (x + 2, false), (x, true), (y + 2, false), (y, true)]

theorem six_ssum (w x y : ℕ) : ssum (six w x y) = 0 := by
  simp [six, ssum, sgn]

/-- one linear family of sixes with constant torque -/
theorem six_family (w x y j : ℕ) :
    wsum 0 (six (w + 8 * j) x y) = wsum 0 (six w (x + 4 * j) (y + 4 * j)) := by
  simp [six, wsum, sgn]; ring

/-- the five `a + b + c = d + w` -/
def five (a b c d w : ℕ) : List (ℕ × Bool) :=
  [(a, true), (d, false), (b, true), (w, false), (c, true)]

/-- two neighbouring fives with the signs `+ −` leave the torque 2 -/
theorem five_adjacent (a b c d w : ℕ) :
    wsum 0 (five a b c d w) - wsum 0 (five (a + 2) (b + 2) (c + 2) (d + 2) (w + 4)) = 2 := by
  simp [five, wsum, sgn]; ring

/-- small change: the coin `{x, x+2, x+4, x+6}` in its orders of torque 6, 8, 10 -/
def coin6 (x : ℕ) : List (ℕ × Bool) := [(x + 4, false), (x, true), (x + 6, true), (x + 2, false)]
def coin8 (x : ℕ) : List (ℕ × Bool) := [(x, true), (x + 2, false), (x + 4, false), (x + 6, true)]
def coin10 (x : ℕ) : List (ℕ × Bool) := [(x, true), (x + 4, false), (x + 2, false), (x + 6, true)]

theorem coin_change (x : ℕ) :
    (ssum (coin6 x) = 0 ∧ wsum 0 (coin6 x) = 6) ∧ (ssum (coin8 x) = 0 ∧ wsum 0 (coin8 x) = 8) ∧
      (ssum (coin10 x) = 0 ∧ wsum 0 (coin10 x) = 10) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [coin6, coin8, coin10, ssum, wsum, sgn] <;> ring

end PowerProducts.TileFrame.K6c

open PowerProducts.TileFrame.K6c in
#print axioms dquad_D
open PowerProducts.TileFrame.K6c in
#print axioms dquad_ssum
open PowerProducts.TileFrame.K6c in
#print axioms triOdd_D
open PowerProducts.TileFrame.K6c in
#print axioms triple_note
open PowerProducts.TileFrame.K6c in
#print axioms six_family
open PowerProducts.TileFrame.K6c in
#print axioms five_adjacent
open PowerProducts.TileFrame.K6c in
#print axioms coin_change
