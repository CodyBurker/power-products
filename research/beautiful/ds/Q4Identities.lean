import Mathlib.Tactic

/-!
Agent DS (exp/beauty-ds): the identities of candidate Q4 ("every column has four cells").
Scratch file, not part of the Lake library: `lake env lean research/beautiful/ds/Q4Identities.lean`.

A *window* is `a, a+g, a+g+h, a+2g+h` (four members of a run with equal outer gaps).
Each identity is proved for a general base `t` by `ring` and then read at `t = 2` (and `u = 3`).
-/
namespace DS.Q4

theorem window_A_gen (t c a g h : ℕ) :
    c ^ a * (t ^ 3 * c) ^ (a + 2 * g + h)
      = (t * c) ^ (a + g) * (t ^ 2 * c) ^ (a + g + h) * t ^ (h + 3 * g) := by ring

/-- A-column `c, 2c, 4c, 8c` with a window: the odd part cancels, a fixed power of 2 is left. -/
theorem window_A (c a g h : ℕ) :
    c ^ a * (8 * c) ^ (a + 2 * g + h) = (2 * c) ^ (a + g) * (4 * c) ^ (a + g + h) * 2 ^ (h + 3 * g) := by
  have := window_A_gen 2 c a g h
  norm_num at this; exact this

/-- Four consecutive odd exponents on `c, 2c, 4c, 8c` leave exactly `256`. -/
theorem window_256 (c x : ℕ) :
    c ^ x * (8 * c) ^ (x + 6) = (2 * c) ^ (x + 2) * (4 * c) ^ (x + 4) * 256 := by
  have := window_A c x 2 2
  norm_num at this; exact this

theorem window_B_gen (t u c a g h : ℕ) :
    (u * c) ^ a * (t ^ 2 * c) ^ (a + 2 * g + h)
      = c ^ (a + g) * (t * c) ^ (a + g + h) * ((t * u) ^ a * t ^ (h + 3 * g)) := by ring

/-- B-column `c, 2c, 3c, 4c` with a window: `6 ^ a` times a fixed power of 2 is left. -/
theorem window_B (c a g h : ℕ) :
    (3 * c) ^ a * (4 * c) ^ (a + 2 * g + h)
      = c ^ (a + g) * (2 * c) ^ (a + g + h) * (6 ^ a * 2 ^ (h + 3 * g)) := by
  have := window_B_gen 2 3 c a g h
  norm_num at this; exact this

/-- Four B-columns on four equally spaced windows, sides `+ - - +`: both primes cancel. -/
theorem four_cancel (a s k : ℕ) :
    (6 ^ a * 2 ^ k) * (6 ^ (a + 3 * s) * 2 ^ k) = (6 ^ (a + s) * 2 ^ k) * (6 ^ (a + 2 * s) * 2 ^ k) := by
  ring

/-- Six B-columns: windows 0, 2, 6 against 1, 3, 4 of seven equally spaced ones. -/
theorem six_cancel (a s k : ℕ) :
    (6 ^ a * 2 ^ k) * (6 ^ (a + 2 * s) * 2 ^ k) * (6 ^ (a + 6 * s) * 2 ^ k)
      = (6 ^ (a + s) * 2 ^ k) * (6 ^ (a + 3 * s) * 2 ^ k) * (6 ^ (a + 4 * s) * 2 ^ k) := by
  ring

/-- Three B-columns: two windows of odd numbers (step 2) against one of V (step 4), `a + a' = a''`. -/
theorem three_cancel (a a' : ℕ) :
    (6 ^ a * 2 ^ 8) * (6 ^ a' * 2 ^ 8) = 6 ^ (a + a') * 2 ^ 16 := by
  ring

theorem column_one_gen (t x : ℕ) : t ^ (x + 6) * (t ^ 2) ^ x = (t ^ 3) ^ (x + 2) := by ring

/-- Column 1 with a window of four consecutive odd numbers: `1^(x+4)`, `2^(x+6) * 4^x = 8^(x+2)`. -/
theorem column_one (x : ℕ) : 2 ^ (x + 6) * 4 ^ x = 8 ^ (x + 2) := by
  have := column_one_gen 2 x
  norm_num at this; exact this

theorem head_square_gen (t s : ℕ) : (t ^ 2) ^ s = t ^ (2 * s) := by ring

/-- Head of some classes `n = 3 (mod 4)`: `4^s = 2^(2s)`. -/
theorem head_square (s : ℕ) : 4 ^ s = 2 ^ (2 * s) := by
  have := head_square_gen 2 s
  norm_num at this; exact this

theorem twisted_gen (t c y : ℕ) :
    (t * c) ^ y * (t ^ 3 * c) ^ (y + 6) = c ^ (y + 4) * (t ^ 2 * c) ^ (y + 2) * (t ^ 2) ^ (y + 7) := by
  ring

/-- The twisted top window (`y = N - 7`): `(2c)^y (8c)^(y+6) = c^(y+4) (4c)^(y+2) * 4^(y+7)`. -/
theorem twisted (c y : ℕ) :
    (2 * c) ^ y * (8 * c) ^ (y + 6) = c ^ (y + 4) * (4 * c) ^ (y + 2) * 4 ^ (y + 7) := by
  have := twisted_gen 2 c y
  norm_num at this; exact this

end DS.Q4

#print axioms DS.Q4.window_256
#print axioms DS.Q4.window_B
#print axioms DS.Q4.twisted
