import LN.LayoutBlocks
import LN.Board
import LN.Greedy
import Slide.Layout

/-!
# A parameter-variant copy of the slide layout (agent EX, M4a) — for small worked examples

`VP` is `Slide.Params` plus four documented knobs; every definition below is a VERBATIM copy of
the namespace `Params` of `Slide/Layout.lean` (head 1d9d65b), except:

* `h` (slide (h)): `hK = some v` replaces `(S + m + ι) % 2` by `v`;
* `c` (length of the C-run, hence `a = m − ι − c`): `cK = some v` replaces `S − (m + ε + h + ι)`;
* `t6` (slide (t), the form of the sixes): `t6K = some v` replaces the rule;
* `T3`: `noSw = true` drops the parity-switch triple `i = F` (allowed only when `a = F`, i.e. the
  A-run consists of fives, and `Σ D` of the other blocks is even — checked for the example);
* the square root `p` is a field of `Params` already (`p` = any odd number with `p² ≤ n`), with
  the start levels `vstart n p` (column `p` starts at level 1 when `n ≡ 1 mod 4`).

With all knobs `none`/`false` and `p = sqp n`, the definitions coincide with those of
`Slide/Layout.lean` (`VP.ofParams`). Variants are a change of parameter choice that keeps the
mechanism; they are NOT the rules of the verified general proof.
-/

namespace PowerProducts.Example

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

structure VP where
  n : ℕ
  σ : ℕ
  τ : ℕ
  m : ℕ
  F : ℕ
  H : ℕ
  p : ℕ
  tl : ℕ
  hK : Option ℕ := none
  cK : Option ℕ := none
  t6K : Option ℕ := none
  noSw : Bool := false

/-- the default variant: the parameters of `params n`, no knob -/
def VP.ofParams (P : Params) : VP := ⟨P.n, P.σ, P.τ, P.m, P.F, P.H, P.p, P.tl, none, none, none, false⟩

/-- start levels with the square root `p` -/
def vstart (n p k : ℕ) : ℕ := if k = 1 ∨ (n % 4 = 1 ∧ k = p) then 1 else 0

/-- usable heights with the square root `p` -/
def vuse (n p k : ℕ) : ℕ := height (2 * n) k - vstart n p k - (if k = 1 ∧ n % 8 = 6 then 1 else 0)

namespace VP

variable (P : VP)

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
def h : ℕ := match P.hK with
  | some v => v
  | none => (P.S + P.m + P.ι) % 2

/-- length of the C-run: `c = |S| − m′ − ε − h − 2ι` with `m′ = m − ι` -/
def c : ℕ := match P.cK with
  | some v => v
  | none => P.S - (P.m + P.ε + P.h + P.ι)

/-- length of the A-run: `a = m′ − c` -/
def a : ℕ := P.m - P.ι - P.c

/-- bottom of the sixes' V-part -/
def x0 : ℕ := 2 * P.σ + 4 * P.a + 4 * P.ε

/-- the lowest `b` of the A-run -/
def bLow : ℕ := 3 * P.σ + 2 * P.a - 2

/-- slide (t): `t6 ∈ {0,1}`, the six block starts at `y0 = x0 − 1 − 2·t6 ≡ bLow (mod 4)` -/
def t6 : ℕ := match P.t6K with
  | some v => v
  | none => if (2 * P.a + 1 + 3 * P.σ) % 4 = 0 then 0 else 1

/-- bottom of the sixes' O-part -/
def y0 : ℕ := P.x0 - 1 - 2 * P.t6

/-! ### The families (blocks and runs of blocks are LN's, `LN/Families.lean`) -/

/-- bottom of the C-run's `s′` block: `s′_j = cS0 + 2j` -/
def cS0 : ℕ := P.σ + 2 * P.a + 2 * P.ε

/-- bottom of the C-run's `b′` block: `b′_j = cB0 + 2j` (slide (h)) -/
def cB0 : ℕ := P.τ + 2 + 2 * P.h

/-- the fives: the A-run pairs `i < F`, `(s_i, v_i) = (σ + 2i, 2σ + 4(a − 1 − i))`, as
`{s_i, v_i, x + 4 ‖ s_i + v_i + 4, x}` with the `i`-th pair `(x, x + 4)` of `xs` -/
def fives (xs : List ℕ) : List Block := aFives P.σ (2 * P.σ + 4 * (P.a - P.F)) xs

/-- `s` of the A-triple `i = F` (the parity switch) -/
def sF : ℕ := P.σ + 2 * P.F

/-- `v` of the A-triple `i = F` -/
def vF : ℕ := 2 * P.σ + 4 * (P.a - P.F - 1)

/-- the A-triples `F < i < a`: `{s_i, v_i ‖ s_i + v_i}`, order `(s, b, v)`, `D = v − s` -/
def aRest : List Block := aTriples (P.σ + 2 * P.F + 2) (2 * P.σ) (P.a - P.F - 1)

/-- the C-triples `{s′_j, b′_j ‖ s′_j + b′_j}`, `j < c`, order `(s′, v′, b′)`, `D = b′ − s′` -/
def cRun : List Block := cTriples P.cS0 P.cB0 P.c

/-- the sixes on the windows `[y0 + 8k, y0 + 8k + 7]`, `k < H`: form 1 for `t6 = 0`
(`y0 ≡ 1 mod 4`), form 3 for `t6 = 1` (`y0 ≡ 3 mod 4`) -/
def sixes : List Block := if P.t6 = 0 then sixes1 P.y0 P.H else sixes3 P.y0 P.H

/-- the 1-triple `{1, N − 2 ‖ N − 1}` (`n ≡ 2 mod 8`) -/
def oneTriple : Block := tripleBlock 1 (2 * P.n - 2)

/-! ### The free runs (CLOSURE.md §4.1 table), as (start, number of elements) -/

/-- R1 starts right above the C-run's `s′` block -/
def r1Start : ℕ := P.cS0 + 2 * P.c

/-- `|R1| = c + 2h + 2ι` (the hole `p²` included when `ε = 1`) -/
def r1Len : ℕ := P.c + 2 * P.h + 2 * P.ι

/-- R2 starts right above the C-run's `b′` block -/
def r2Start : ℕ := P.cB0 + 2 * P.c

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
`t6 = 0`: `{r+1, r+5 ‖ r, r+6}` (`winLA0`, `D = −7`); `t6 = 1`: `{r+3, r+7 ‖ r+4, r+6}` (`winLA1`,
`D = 5`) -/
def windowBlock : Block := if P.t6 = 0 then winLA0 P.r3Start else winLA1 P.r3Start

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

/-- the fives: five `i` uses `s_i, v_i, s_i + v_i + 4` and the `i`-th pair of `fivePairs` -/
def T5 : List Block := P.fives P.fivePairs

/-- the sixes -/
def T6 : List Block := P.sixes

/-- all triples except the A-triple `i = F` (the parity switch): A-triples `F < i < a`, the
C-triples, the 1-triple -/
def T3rest : List Block := P.aRest ++ P.cRun ++ (if P.ι = 1 then [P.oneTriple] else [])

/-- everything that is balanced by mirroring, except the switch triple -/
def core : List Block := P.T3rest ++ P.T5 ++ P.T6 ++ P.Qrest

/-- the A-triple `i = F`, in the order that makes `Σ D` even: `(s, b, v)` with `D = v − s` (odd)
or `(b, v, s)` with `D = v + 2s` (even) -/
def switch : Block :=
  if ((P.core.map (wsum 0)).sum + wsum 0 (tripleBlock P.sF P.vF)) % 2 = 0 then
    tripleBlock P.sF P.vF
  else tripleBlock' P.sF P.vF

/-- the triples -/
def T3 : List Block := if P.noSw then P.T3rest else P.switch :: P.T3rest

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
  (if P.n % 8 = 6 then [Piece.loose (2 ^ P.tl)]
   else if P.n % 8 = 2 then [] else [Piece.loose P.z]) ++
    (if P.ε = 1 then [Piece.square P.p P.e] else [])

/-- bound for `|D|` of the mirrored blocks: `M = 3N` (LN's `hM_slide`) -/
def M : ℤ := 6 * P.n

end VP

end PowerProducts.Example
