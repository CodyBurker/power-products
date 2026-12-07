import Mathlib.Tactic

/-!
# Design L: the atoms of `PROOF.md` §3 are zero-sum and have the stated 2-adic defects

The four definitions below are verbatim copies of those in
`research/binary_final/Obligations.lean` (branch `exp/binary-final`), repeated here only so that
this file checks on its own; the theorems are meant to be restated against the originals.
A signed group lists (exponent, side) in position order; `true` is the left-hand side.
-/

namespace DesignL

abbrev SignedGroup := List (ℕ × Bool)

def lhsSum (g : SignedGroup) : ℕ := ((g.filter (fun t => t.2)).map Prod.fst).sum

def rhsSum (g : SignedGroup) : ℕ := ((g.filter (fun t => !t.2)).map Prod.fst).sum

def ZeroSum (g : SignedGroup) : Prop := lhsSum g = rhsSum g

def defectAt : ℕ → SignedGroup → ℤ
  | _, [] => 0
  | s, (e, b) :: g => (if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ)) + defectAt (s + 1) g

def gDefect (g : SignedGroup) : ℤ := defectAt 0 g

/-- C-triple `{s, b | v}` with `b = s + 4c`, `v = s + b`, order `(s, v, b)`: size `4c`. -/
theorem cTriple (s c : ℕ) :
    ZeroSum [(s, true), (2 * s + 4 * c, false), (s + 4 * c, true)] ∧
      (gDefect [(s, true), (2 * s + 4 * c, false), (s + 4 * c, true)]).natAbs = 4 * c := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

/-- The parity switch: the same triple in the order `(v, b, s)` has size `b + 2s` (odd if `b` is). -/
theorem cTriple_switch (s c : ℕ) :
    ZeroSum [(2 * s + 4 * c, false), (s + 4 * c, true), (s, true)] ∧
      (gDefect [(2 * s + 4 * c, false), (s + 4 * c, true), (s, true)]).natAbs = (s + 4 * c) + 2 * s := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

/-- A-triple `{s, v | s + v}`, order `(s, s+v, v)`: size `v - s` (here `s ≤ v`). -/
theorem aTriple (s v : ℕ) (h : s ≤ v) :
    ZeroSum [(s, true), (s + v, false), (v, true)] ∧
      (gDefect [(s, true), (s + v, false), (v, true)]).natAbs = v - s := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]
  · simp [gDefect, defectAt]; omega

/-- Five `{s, v, x+2 | s+v+2, x}`, order `(x+2, x, s, s+v+2, v)`: defect `x + s + 6 - v`. -/
theorem five (s v x : ℕ) :
    ZeroSum [(x + 2, true), (x, false), (s, true), (s + v + 2, false), (v, true)] ∧
      gDefect [(x + 2, true), (x, false), (s, true), (s + v + 2, false), (v, true)]
        = (x : ℤ) + s + 6 - v := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

/-- Six `{y+1, y+2, y+6 | y, y+4, y+5}`, order `(y+2, y, y+4, y+6, y+1, y+5)`: size `y + 11`. -/
theorem six (y : ℕ) :
    ZeroSum [(y + 2, true), (y, false), (y + 4, false), (y + 6, true), (y + 1, true),
        (y + 5, false)] ∧
      (gDefect [(y + 2, true), (y, false), (y + 4, false), (y + 6, true), (y + 1, true),
        (y + 5, false)]).natAbs = y + 11 := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

/-- Block quad `{x, x+3d | x+d, x+2d}` in increasing order: size `4d`. -/
theorem blockQuad (x d : ℕ) :
    ZeroSum [(x, true), (x + d, false), (x + 2 * d, false), (x + 3 * d, true)] ∧
      (gDefect [(x, true), (x + d, false), (x + 2 * d, false), (x + 3 * d, true)]).natAbs
        = 4 * d := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

/-- Two dominoes `(A, A+d)`, `(B, B+d)`: `{A, B+d | A+d, B}` in the order `(A+d, A, B+d, B)`
has defect `B - A - 2d`. -/
theorem dominoQuad (A B d : ℕ) :
    ZeroSum [(A + d, false), (A, true), (B + d, true), (B, false)] ∧
      gDefect [(A + d, false), (A, true), (B + d, true), (B, false)] = (B : ℤ) - A - 2 * d := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

/-- Coin 1: `{x, x+4 | x+1, x+3}` in the order `(x+3, x+4, x, x+1)`. -/
theorem coin1 (x : ℕ) :
    ZeroSum [(x + 3, false), (x + 4, true), (x, true), (x + 1, false)] ∧
      (gDefect [(x + 3, false), (x + 4, true), (x, true), (x + 1, false)]).natAbs = 1 := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

/-- Coin 2: `{x+9, x+17 | x+11, x+15}` in the order `(x+11, x+9, x+17, x+15)`. -/
theorem coin2 (x : ℕ) :
    ZeroSum [(x + 11, false), (x + 9, true), (x + 17, true), (x + 15, false)] ∧
      (gDefect [(x + 11, false), (x + 9, true), (x + 17, true), (x + 15, false)]).natAbs = 2 := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

/-- Coin 4: `{x, x+14 | x+6, x+8}` in the order `(x+6, x, x+14, x+8)`; in `PROOF.md` the first
element is `x₁ - 1`. -/
theorem coin4 (x : ℕ) :
    ZeroSum [(x + 6, false), (x, true), (x + 14, true), (x + 8, false)] ∧
      (gDefect [(x + 6, false), (x, true), (x + 14, true), (x + 8, false)]).natAbs = 4 := by
  constructor
  · simp [ZeroSum, lhsSum, rhsSum]; omega
  · simp [gDefect, defectAt]; omega

end DesignL

#print axioms DesignL.cTriple
#print axioms DesignL.cTriple_switch
#print axioms DesignL.aTriple
#print axioms DesignL.five
#print axioms DesignL.six
#print axioms DesignL.blockQuad
#print axioms DesignL.dominoQuad
#print axioms DesignL.coin1
#print axioms DesignL.coin2
#print axioms DesignL.coin4
