import LN.Chains
import LN.Greedy

/-!
# The slide design as executable definitions (agent LA)

This file is the **authoritative statement of the construction** ("slide design": Agent G's
Tiling v3.0 layout with Agent CL's three slides and search-free closure,
`research/beautiful/cl/CLOSURE.md` §4 on `exp/beauty-cl`; deviations are listed in
`Slide/README.md`). Everything is a computable function; nothing here is a theorem about the
conjecture. The proof obligations are the specs of `Slide/Spec.lean`.

Design:

* `Params` holds the eight numbers the construction depends on: `n`, the chain ends `σ`, `τ`,
  the class counts `m`, `F`, `H` (columns of usable height odd, `≡ 1`, `≡ 2 (mod 4)`), the square
  root `p` and `tl = ⌊log₂ 2n⌋`. Every block, run and tile is a function of a `Params` (namespace
  `Params`), so generic lemmas can be stated for arbitrary parameters.
* `params n` instantiates them for the board `1..2n`.
* Usable heights: `start n k`, `use n k` (column 1 starts at level 1; column `p` too when
  `n ≡ 1 (mod 4)`; column 1 loses its top cell when `n ≡ 6 (mod 8)`).

All quantities are natural numbers. Subtractions are truncated; `PositionSpec` (in
`Slide/Spec.lean`) says they are honest. Blocks are written additively (from the bottom of their
run) wherever possible, so that zero sums hold for arbitrary parameters.

Notation (CLOSURE.md §4.1): `N = 2n`; O = odd exponents `(N/4, N]`, V = exponents `≡ 2 (mod 4)` in
`(N/2, N]`; `S = (τ − σ)/2 + 1`; `ε = [n ≡ 1 mod 4]`, `ι = [n ≡ 2 mod 8]`,
`θ = [n mod 8 ∈ {1,2,4,7}]`, `zv = [n mod 8 ∈ {0,3,5}]`.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-! ## The square root -/

/-- the largest odd `p` with `p² ≤ n` (for `n ≥ 1`) -/
def sqp (n : ℕ) : ℕ := if Nat.sqrt n % 2 = 1 then Nat.sqrt n else Nat.sqrt n - 1

/-- characterization of `sqp`: odd, `p² ≤ n < (p+2)²` -/
theorem sqp_spec (n : ℕ) (hn : 1 ≤ n) :
    sqp n % 2 = 1 ∧ sqp n * sqp n ≤ n ∧ n < (sqp n + 2) * (sqp n + 2) := by
  have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have h0 : 1 ≤ Nat.sqrt n := by
    rcases Nat.eq_zero_or_pos (Nat.sqrt n) with h | h
    · rw [h] at h2; omega
    · exact h
  unfold sqp
  split_ifs with hodd
  · refine ⟨hodd, h1, lt_of_lt_of_le h2 ?_⟩
    exact Nat.mul_le_mul (by omega) (by omega)
  · refine ⟨by omega, le_trans (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) h1, ?_⟩
    rw [show Nat.sqrt n - 1 + 2 = Nat.sqrt n + 1 by omega]
    exact h2

/-! ## Columns: start level and usable height -/

/-- column 1 starts at level 1 (the cell `1` is not tiled); so does column `p` when
`n ≡ 1 (mod 4)` (the cell `p` belongs to the square piece) -/
def start (n k : ℕ) : ℕ := if k = 1 ∨ (n % 4 = 1 ∧ k = sqp n) then 1 else 0

/-- usable height of column `k`: `height − start`, and column 1 loses its top cell `2^t` when
`n ≡ 6 (mod 8)` -/
def use (n k : ℕ) : ℕ := height (2 * n) k - start n k - (if k = 1 ∧ n % 8 = 6 then 1 else 0)

/-! ## The parameters -/

/-- the numbers the construction depends on -/
structure Params where
  /-- the board is `1..2n` -/
  n : ℕ
  /-- least odd number `> N/4` (bottom of the O chain) -/
  σ : ℕ
  /-- greatest odd number `≤ N/2` (top of `S`) -/
  τ : ℕ
  /-- number of columns of odd usable height -/
  m : ℕ
  /-- number of columns of usable height `≡ 1 (mod 4)` (= number of fives) -/
  F : ℕ
  /-- number of columns of usable height `≡ 2 (mod 4)` (= number of sixes) -/
  H : ℕ
  /-- the square piece is `(p²)^e = p^(2e)` -/
  p : ℕ
  /-- `⌊log₂ 2n⌋` -/
  tl : ℕ

/-- the parameters of the board `1..2n` -/
def params (n : ℕ) : Params where
  n := n
  σ := sigma (2 * n)
  τ := tau (2 * n)
  m := classCount (use n) (oddCols (2 * n)) 1 + classCount (use n) (oddCols (2 * n)) 3
  F := classCount (use n) (oddCols (2 * n)) 1
  H := classCount (use n) (oddCols (2 * n)) 2
  p := sqp n
  tl := Nat.log 2 (2 * n)

namespace Params

variable (P : Params)

/-! ### Residue flags and the three slides -/

/-- `|S|`: the number of odd numbers in `[σ, τ]` -/
def S : ℕ := (P.τ - P.σ) / 2 + 1

/-- `ε = [n ≡ 1 (mod 4)]`: the square piece exists -/
def ε : ℕ := if P.n % 4 = 1 then 1 else 0

/-- `ι = [n ≡ 2 (mod 8)]`: the triple `{1, N−2 ‖ N−1}` exists -/
def ι : ℕ := if P.n % 8 = 2 then 1 else 0

/-- `θ = [n mod 8 ∈ {1, 2, 4, 7}]`: the top exponent `N − 1` is not in a free run (slide (top)) -/
def θ : ℕ := if P.n % 8 = 1 ∨ P.n % 8 = 2 ∨ P.n % 8 = 4 ∨ P.n % 8 = 7 then 1 else 0

/-- `zv = [n mod 8 ∈ {0, 3, 5}]`: the loose exponent is the top of `W` -/
def zv : ℕ := if P.n % 8 = 0 ∨ P.n % 8 = 3 ∨ P.n % 8 = 5 then 1 else 0

/-- slide (h): `h ∈ {0,1}` with `c ≡ ε (mod 2)` -/
def h : ℕ := (P.S + P.m + P.ι) % 2

/-- length of the C-run: `c = |S| − m′ − ε − h − 2ι` with `m′ = m − ι` -/
def c : ℕ := P.S - (P.m + P.ε + P.h + P.ι)

/-- length of the A-run: `a = m′ − c` -/
def a : ℕ := P.m - P.ι - P.c

/-- bottom of the sixes' V-part -/
def x0 : ℕ := 2 * P.σ + 4 * P.a + 4 * P.ε

/-- the lowest `b` of the A-run -/
def bLow : ℕ := 3 * P.σ + 2 * P.a - 2

/-- slide (t): `t6 ∈ {0,1}`, the six block starts at `y0 = x0 − 1 − 2·t6 ≡ bLow (mod 4)` -/
def t6 : ℕ := if (2 * P.a + 1 + 3 * P.σ) % 4 = 0 then 0 else 1

/-- bottom of the sixes' O-part -/
def y0 : ℕ := P.x0 - 1 - 2 * P.t6

/-! ### The families -/

/-- A-run: `s_i = σ + 2i` -/
def sA (i : ℕ) : ℕ := P.σ + 2 * i

/-- A-run: `v_i = 2σ + 4(a − 1 − i)` -/
def vA (i : ℕ) : ℕ := 2 * P.σ + 4 * (P.a - 1 - i)

/-- A-run: `b_i = s_i + v_i` -/
def bA (i : ℕ) : ℕ := P.sA i + P.vA i

/-- the A-triple `s_i + v_i = b_i`, order `(s, b, v)`: `D = v − s` (odd) -/
def aTriple (i : ℕ) : Block := [(P.sA i, true), (P.bA i, false), (P.vA i, true)]

/-- the same triple in the order `(b, v, s)`: `D = v + 2s` (even); the parity switch -/
def aTripleAlt (i : ℕ) : Block := [(P.bA i, false), (P.vA i, true), (P.sA i, true)]

/-- the five `{s_i, v_i, x + 4 ‖ b_i + 4, x}` for a pair `(x, x + 4)` -/
def five (x i : ℕ) : Block :=
  [(x + 4, true), (x, false), (P.sA i, true), (P.bA i + 4, false), (P.vA i, true)]

/-- C-run: `s′_j = σ + 2a + 2ε + 2j` -/
def sC (j : ℕ) : ℕ := P.σ + 2 * P.a + 2 * P.ε + 2 * j

/-- C-run: `b′_j = τ + 2 + 2h + 2j` -/
def bC (j : ℕ) : ℕ := P.τ + 2 + 2 * P.h + 2 * j

/-- the C-triple `s′_j + b′_j = v′_j`, order `(s′, v′, b′)`: `D = b′ − s′` -/
def cTriple (j : ℕ) : Block := [(P.sC j, true), (P.sC j + P.bC j, false), (P.bC j, true)]

/-- the six on the window `[y, y+7]`, `y = y0 + 8k`: for `t6 = 0` (`y ≡ 1 mod 4`)
`(y+1) + (y+2) + (y+6) = y + (y+4) + (y+5)`, for `t6 = 1` (`y ≡ 3 mod 4`)
`y + (y+4) + (y+7) = (y+2) + (y+3) + (y+6)` -/
def six (k : ℕ) : Block :=
  if P.t6 = 0 then
    [(P.y0 + 8 * k + 2, true), (P.y0 + 8 * k, false), (P.y0 + 8 * k + 4, false),
     (P.y0 + 8 * k + 6, true), (P.y0 + 8 * k + 1, true), (P.y0 + 8 * k + 5, false)]
  else
    [(P.y0 + 8 * k, true), (P.y0 + 8 * k + 2, false), (P.y0 + 8 * k + 3, false),
     (P.y0 + 8 * k + 4, true), (P.y0 + 8 * k + 7, true), (P.y0 + 8 * k + 6, false)]

/-- the 1-triple `{1, N − 2 ‖ N − 1}` (`n ≡ 2 mod 8`) -/
def oneTriple : Block := [(1, true), (2 * P.n - 1, false), (2 * P.n - 2, true)]

/-! ### The free runs (CLOSURE.md §4.1 table), as (start, number of elements) -/

/-- R1 starts right above the C-run's `s′` block -/
def r1Start : ℕ := P.sC P.c

/-- `|R1| = c + 2h + 2ι` (the hole `p²` included when `ε = 1`) -/
def r1Len : ℕ := P.c + 2 * P.h + 2 * P.ι

/-- R2 starts right above the C-run's `b′` block -/
def r2Start : ℕ := P.bC P.c

/-- R2 ends at `y0 − 2` -/
def r2Len : ℕ := (P.y0 - P.r2Start) / 2

/-- R3 starts right above the sixes -/
def r3Start : ℕ := P.y0 + 8 * P.H

/-- R3 ends at `bLow − 2` -/
def r3Len : ℕ := (P.bLow - P.r3Start) / 2

/-- the fives' domino `{b_F + 2, b_F + 4}` between the triples' `b` and the fives' `b + 4` -/
def domStart : ℕ := P.bLow + 2 * (P.a - P.F)

/-- R4 starts right above the fives' `b + 4` block -/
def r4Start : ℕ := 3 * P.σ + 4 * P.a + 2

/-- R4 ends at `N − 1 − 2θ` -/
def r4Len : ℕ := (2 * P.n + 1 - 2 * P.θ - P.r4Start) / 2

/-- W starts right above the sixes' V-part -/
def wStart : ℕ := P.x0 + 8 * P.H

/-- `|W| − zv = c + h + ι − 2H − zv`: W without its top element when that is the loose exponent -/
def wLen : ℕ := P.c + P.h + P.ι - 2 * P.H - P.zv

/-! ### The hole `p²` in R1 (`ε = 1`) -/

/-- the square `p²` -/
def sq : ℕ := P.p * P.p

/-- offset of the hole in R1 (in chain steps) -/
def holeOff : ℕ := (P.sq - P.r1Start) / 2

/-- R1 as even runs `(start, number of dominoes)`: whole (`ε = 0`), or the two sides of the hole;
when the hole is at an odd offset its neighbours `p² ∓ 2` are left out (they are the hole pair) -/
def r1Pieces : List (ℕ × ℕ) :=
  if P.ε = 1 then
    [(P.r1Start, P.holeOff / 2),
     (P.sq + 2 + 2 * (P.holeOff % 2), (P.r1Len - 1 - P.holeOff) / 2)]
  else [(P.r1Start, P.r1Len / 2)]

/-- the hole pair `{p² − 2, p² + 2}` (by its lower element), when the hole is at an odd offset -/
def holePairs : List ℕ := if P.ε = 1 ∧ P.holeOff % 2 = 1 then [P.sq - 2] else []

/-! ### The window quad -/

/-- number of O-dominoes before the window quad -/
def oDom0 : ℕ := (P.r1Pieces.map Prod.snd).sum + P.r2Len / 2 + P.r3Len / 2 + 1 + P.r4Len / 2

/-- `win = 1` iff the window quad is used (iff the number of O-dominoes is odd) -/
def win : ℕ := P.oDom0 % 2

/-- the window quad at the bottom of W, written from `r = r3Start`:
`t6 = 1`: `{r+3, r+7 ‖ r+4, r+6}`; `t6 = 0`: `{r+1, r+5 ‖ r, r+6}` -/
def windowBlock : Block :=
  if P.t6 = 0 then
    [(P.r3Start, false), (P.r3Start + 1, true), (P.r3Start + 5, true), (P.r3Start + 6, false)]
  else
    [(P.r3Start + 3, true), (P.r3Start + 4, false), (P.r3Start + 6, false), (P.r3Start + 7, true)]

/-- R3 as even runs: whole, or (window used) one left-over domino and the rest from `r + 8` -/
def r3Pieces : List (ℕ × ℕ) :=
  if P.win = 1 then [(P.r3Start + 2 * (1 - P.t6), 1), (P.r3Start + 8, P.r3Len / 2 - 2)]
  else [(P.r3Start, P.r3Len / 2)]

/-- W as an even run; the window quad takes its bottom domino -/
def wPieces : List (ℕ × ℕ) :=
  if P.win = 1 then [(P.wStart + 8, P.wLen / 2 - 1)] else [(P.wStart, P.wLen / 2)]

/-! ### The closure (CLOSURE.md Theorem 3 (a); LN's `closure_pairs`, made explicit) -/

/-- the free O-runs `(start, number of dominoes)` after hole and window -/
def Os : List (ℕ × ℕ) :=
  P.r1Pieces ++ [(P.r2Start, P.r2Len / 2)] ++ P.r3Pieces ++ [(P.domStart, 1)] ++
    [(P.r4Start, P.r4Len / 2)]

/-- the free V-runs `(start, number of dominoes)` -/
def Vs : List (ℕ × ℕ) := P.wPieces

/-- starts of the AP quads (two consecutive O-dominoes of one run) -/
def apA : List ℕ := P.Os.flatMap fun r => apStarts r.1 r.2

/-- bottoms of the left-over O-dominoes (one per O-run with an odd number of dominoes) -/
def left2 : List ℕ := P.Os.flatMap fun r => leftover r.1 r.2

/-- bottoms of the ready-made pairs of difference 4: V-dominoes and the hole pair -/
def pairs4 : List ℕ := (P.Vs.flatMap fun r => domBottoms r.1 4 r.2) ++ P.holePairs

/-- number of AP quads re-cut into two pairs of difference 4 for the fives -/
def recuts : ℕ := (P.F - P.pairs4.length) / 2

/-- the `F` pairs of difference 4 given to the fives (by their lower elements) -/
def fivePairs : List ℕ :=
  P.pairs4.take P.F ++ (P.apA.take P.recuts).flatMap fun x => [x, x + 2]

/-- the bank: starts of the AP quads that remain -/
def bank : List ℕ := P.apA.drop P.recuts

/-- the closing quads that are not AP quads: the window quad, pairs of V-dominoes / hole pair,
pairs of left-over O-dominoes -/
def Qrest : List Block :=
  (if P.win = 1 then [P.windowBlock] else []) ++ pairUp 4 (P.pairs4.drop P.F) ++ pairUp 2 P.left2

/-- the bank's quads -/
def Qa : List Block := P.bank.map apBlock

/-- all quads -/
def Q : List Block := P.Qrest ++ P.Qa

/-! ### The inventory -/

/-- the fives: five `i` uses `s_i, v_i, b_i + 4` and the `i`-th pair -/
def T5 : List Block := List.zipWith P.five P.fivePairs (List.range P.F)

/-- the sixes -/
def T6 : List Block := (List.range P.H).map P.six

/-- all triples except the A-triple `i = F` (the parity switch): A-triples `F < i < a`, the
C-triples, the 1-triple -/
def T3rest : List Block :=
  (List.range (P.a - P.F - 1)).map (fun i => P.aTriple (P.F + 1 + i)) ++
    (List.range P.c).map P.cTriple ++ (if P.ι = 1 then [P.oneTriple] else [])

/-- everything that is balanced by mirroring, except the switch triple -/
def core : List Block := P.T3rest ++ P.T5 ++ P.T6 ++ P.Qrest

/-- the A-triple `i = F`, in the order that makes `Σ D` even -/
def switch : Block :=
  if ((P.core.map (wsum 0)).sum + wsum 0 (P.aTriple P.F)) % 2 = 0 then P.aTriple P.F
  else P.aTripleAlt P.F

/-- the triples -/
def T3 : List Block := P.switch :: P.T3rest

/-- the blocks balanced by mirroring (`F` of `solution_of_inventory`) -/
def Fl : List Block := P.T3 ++ P.T5 ++ P.T6 ++ P.Qrest

/-! ### The pieces -/

/-- the loose exponent: `N − 1` (`θ = 1`), else the element above the shortened `W` -/
def z : ℕ := if P.θ = 1 then 2 * P.n - 1 else P.wStart + 4 * P.wLen

/-- the exponent of the square piece: `e = σ + 2a` (`2e = 2σ + 4a ∈ V`) -/
def e : ℕ := P.σ + 2 * P.a

/-- the pieces: the square `(p²)^e = p^(2e)` (`ε = 1`); `1^z`, or `1^(2^t)` for `n ≡ 6 (mod 8)`,
or nothing for `n ≡ 2 (mod 8)` -/
def pieces : List Piece :=
  (if P.ε = 1 then [Piece.square P.p P.e] else []) ++
    (if P.n % 8 = 6 then [Piece.loose (2 ^ P.tl)]
     else if P.n % 8 = 2 then [] else [Piece.loose P.z])

/-- bound for `|D|` of the mirrored blocks: `M = 3N` -/
def M : ℤ := 6 * P.n

end Params

end PowerProducts.Slide
