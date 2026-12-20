import FC.Crumbs
import FC.Shed
import LN.LayoutBlocks
import LN.Chains
import Slide.Layout

/-!
# FC — the free-column version of Free Sixes as executable definitions (agent LF)

**The authoritative statement of the construction** (generator-specific part: fold + slide, fives
from fold triples, free sixes — Agent C's `build_fc.py` rules, `CANDIDATE_FREE_COLUMN.md` §2,
with the deviations listed in `FC/README.md`). Everything is a computable function of a `Params`;
nothing here is a theorem. Only `Slide.sqp` (the odd square root) is taken from `Slide/`.

`N = 2n`; `σ`, `τ` = least, greatest odd number in `(N/4, N/2]`; `S = (τ − σ)/2 + 1`;
`dn = [n ≡ 1 mod 4]` (`d = −1`), `up = [n ≡ 2 mod 4]` (`d = +1`). No `h`, `ε`, `ι`, `θ`, `z`,
window, hole pair, 1-triple.

| chain | block | bottom | members |
|---|---|---|---|
| O | fold `s` (fives `i < F`, switch `i = F`, `aRest`) | `σ` | `a` |
| O | slide `s′` | `σ + 2a` | `c` |
| O | **R1** (free); `n` (square, `dn`) | `σ + 2a + 2c` | `c + dn`, `dn` |
| O | slide `b′` | `τ + 2` | `c` |
| O | **R23** (free; hole `p²` when `dn`) | `τ + 2c + 2` | `(bLow − τ − 2c − 2)/2` |
| O | fold `b` (`i ≥ F`, downwards); **domino**; fives' `b + 4` | `bLow = 3σ + 2a − 2` | `a − F`, 2, `F` |
| O | **R4** (free) | `3σ + 4a + 2` | up to `N − 1` |
| V | fold `v` | `2σ` | `a` |
| V | **W** (free) | `2σ + 4a` | `c + dn` |
| V | slide `v′ = s′ + b′`; `2n` (square, `dn`) | `σ + 2a + τ + 2` | `c`, `dn` |

Closure (`FC/Shed.lean`, no parity condition): the free runs `Os`, `Vs` pair up; with
`f = F + H`, the pairs of difference 4 are `D4 = d4all (apO Os) (dom4 Vs) f` (V-dominoes, then
re-cut AP quads, bottom-up); the fives take `D4[0, F)`, the sixes `D4[F, F + H)` and the first `H`
AP quads that are not re-cut; the bank is the rest of the AP quads; the other pairs of difference
4 and the leftover O-dominoes pair into quads. The crumbs `cr` are `2^t` (`up`), the tops of the
odd runs, the odd pair of difference 4 and the odd O-domino — on the cells `1, 2, 4, …` of
column 1 in decreasing order (the largest on the cell 1). The fold triple `i = F` is the parity switch, by the parity of
`Σ D + torque cr`.
-/

namespace PowerProducts.FC

open PowerProducts PowerProducts.TileFrame

/-- the root of the square: the largest odd `p` with `p² ≤ 3n/2` -/
def sqroot (n : ℕ) : ℕ := Slide.sqp (3 * n / 2)

/-- **the free six** of the pair `{w, w + 4}` and the AP block `{x, x + 2, x + 4, x + 6}`:
`x+, (x+2)−, (w+4)+, w−, (x+6)−, (x+4)+` (`D = 2 − w`) -/
def freeSix (w x : ℕ) : Block :=
  [(x, true), (x + 2, false), (w + 4, true), (w, false), (x + 6, false), (x + 4, true)]

/-- the numbers the construction depends on -/
structure Params where
  /-- the board is `1..2n` -/
  n : ℕ
  /-- least odd number `> N/4` -/
  σ : ℕ
  /-- greatest odd number `≤ N/2` -/
  τ : ℕ
  /-- number of columns `≥ 3` of odd usable height -/
  m : ℕ
  /-- number of columns `≥ 3` of usable height `≡ 1 (mod 4)` -/
  F : ℕ
  /-- number of columns `≥ 3` of usable height `≡ 2 (mod 4)` -/
  H : ℕ
  /-- the root of the square (used when `d = −1`) -/
  p : ℕ

/-- the parameters of the board `1..2n` -/
def params (n : ℕ) : Params where
  n := n
  σ := sigma (2 * n)
  τ := tau (2 * n)
  m := classCount (use3 n (sqroot n)) (cols3 (2 * n)) 1 +
    classCount (use3 n (sqroot n)) (cols3 (2 * n)) 3
  F := classCount (use3 n (sqroot n)) (cols3 (2 * n)) 1
  H := classCount (use3 n (sqroot n)) (cols3 (2 * n)) 2
  p := sqroot n

namespace Params

variable (P : Params)

/-- `d = −1`: the square exists -/
def dn : ℕ := _root_.PowerProducts.FC.dn P.n

/-- `d = +1`: `2^t` is a crumb -/
def up : ℕ := _root_.PowerProducts.FC.up P.n

/-- `|S|`: the number of odd numbers in `[σ, τ]` -/
def S : ℕ := (P.τ - P.σ) / 2 + 1

/-- length of the slide: `c = |S| − m − 2·dn` -/
def c : ℕ := P.S - (P.m + 2 * P.dn)

/-- length of the fold: `a = m − c` -/
def a : ℕ := P.m - P.c

/-! ### The families -/

/-- bottom of the slide's `s′`: `s′_j = cS0 + 2j` -/
def cS0 : ℕ := P.σ + 2 * P.a

/-- bottom of the slide's `b′`: `b′_j = cB0 + 2j` -/
def cB0 : ℕ := P.τ + 2

/-- the lowest `b` of the fold -/
def bLow : ℕ := 3 * P.σ + 2 * P.a - 2

/-- the fives: the fold pairs `i < F`, `(s_i, v_i) = (σ + 2i, 2σ + 4(a − 1 − i))`, with the `i`-th
pair `(x, x + 4)` of `xs`: `{s_i, v_i, x + 4 ‖ s_i + v_i + 4, x}` -/
def fives (xs : List ℕ) : List Block := aFives P.σ (2 * P.σ + 4 * (P.a - P.F)) xs

/-- `s` of the fold triple `i = F` (the parity switch) -/
def sF : ℕ := P.σ + 2 * P.F

/-- `v` of the fold triple `i = F` -/
def vF : ℕ := 2 * P.σ + 4 * (P.a - P.F - 1)

/-- the fold triples `F < i < a`: `{s_i, v_i ‖ s_i + v_i}` -/
def aRest : List Block := aTriples (P.σ + 2 * P.F + 2) (2 * P.σ) (P.a - P.F - 1)

/-- the slide triples `{s′_j, b′_j ‖ s′_j + b′_j}`, `j < c` -/
def cRun : List Block := cTriples P.cS0 P.cB0 P.c

/-- all triples except the switch -/
def T3rest : List Block := P.aRest ++ P.cRun

/-! ### The free runs, as (bottom, number of members) -/

/-- the square `p²` -/
def sq : ℕ := P.p * P.p

/-- R1: the free top of `S` -/
def r1 : ℕ × ℕ := (P.cS0 + 2 * P.c, P.c + P.dn)

/-- R23 starts right above the slide's `b′` -/
def r23Start : ℕ := P.cB0 + 2 * P.c

/-- R23 (it ends at `bLow − 2`); for `d = −1` the two sides of the hole `p²` -/
def r23 : List (ℕ × ℕ) :=
  if P.dn = 1 then [(P.r23Start, (P.sq - P.r23Start) / 2), (P.sq + 2, (P.bLow - P.sq - 2) / 2)]
  else [(P.r23Start, (P.bLow - P.r23Start) / 2)]

/-- the fives' domino `{b_F + 2, b_F + 4}` -/
def dom : ℕ × ℕ := (P.bLow + 2 * (P.a - P.F), 2)

/-- R4: from the fives' `b + 4` to `N − 1` -/
def r4 : ℕ × ℕ := (3 * P.σ + 4 * P.a + 2, (2 * P.n + 1 - (3 * P.σ + 4 * P.a + 2)) / 2)

/-- the free O-runs -/
def Os : List (ℕ × ℕ) := [P.r1] ++ P.r23 ++ [P.dom, P.r4]

/-- the free V-run W -/
def Vs : List (ℕ × ℕ) := [(2 * P.σ + 4 * P.a, P.c + P.dn)]

/-! ### The closure -/

/-- the number of pairs of difference 4 to deliver -/
def f : ℕ := P.F + P.H

/-- all pairs of difference 4 (by their lower elements): V-dominoes, then re-cut AP quads -/
def D4 : List ℕ := d4all (apO P.Os) (dom4 P.Vs) P.f

/-- the number of re-cut AP quads -/
def rc : ℕ := recuts P.f (dom4 P.Vs).length

/-- the fives take the first `F` pairs of difference 4 -/
def fivePairs : List ℕ := P.D4.take P.F

/-- the sixes take the next `H` -/
def sixPairs : List ℕ := (P.D4.take P.f).drop P.F

/-- the sixes take the first `H` AP quads that are not re-cut -/
def sixBlocks : List ℕ := ((apO P.Os).drop P.rc).take P.H

/-- the bank: the AP quads that remain -/
def bank : List ℕ := (apO P.Os).drop (P.rc + P.H)

/-- the crumbs: `2^t` (`d = +1`), the tops of the odd runs, the odd pair of difference 4, the odd
O-domino -/
def crRaw : List ℕ :=
  (if P.up = 1 then [2 ^ Nat.log 2 (2 * P.n)] else []) ++ crumbsOf P.Os P.Vs P.f

/-- the crumbs in the order of their cells `1, 2, 4, …`: the largest on the cell 1 -/
def cr : List ℕ := P.crRaw.mergeSort fun x y => decide (y ≤ x)

/-- the closing quads that are not AP quads -/
def Qrest : List Block := pairUp 4 (P.D4.drop P.f) ++ pairUp 2 (left2 P.Os)

/-- the bank's quads -/
def Qa : List Block := P.bank.map apBlock

/-- all quads -/
def Q : List Block := P.Qrest ++ P.Qa

/-! ### The inventory -/

/-- the fives -/
def T5 : List Block := P.fives P.fivePairs

/-- the sixes -/
def T6 : List Block := List.zipWith freeSix P.sixPairs P.sixBlocks

/-- everything that is balanced by mirroring, except the switch triple -/
def core : List Block := P.T3rest ++ P.T5 ++ P.T6 ++ P.Qrest

/-- the fold triple `i = F`, in the order that makes `Σ D + torque cr` even: `(s, b, v)` with
`D = v − s` (odd) or `(b, v, s)` with `D = v + 2s` (even) -/
def switch : Block :=
  if ((P.core.map (wsum 0)).sum + wsum 0 (tripleBlock P.sF P.vF) + (torque P.cr : ℤ)) % 2 = 0 then
    tripleBlock P.sF P.vF
  else tripleBlock' P.sF P.vF

/-- the triples -/
def T3 : List Block := P.switch :: P.T3rest

/-- the blocks balanced by mirroring -/
def Fl : List Block := P.T3 ++ P.T5 ++ P.T6 ++ P.Qrest

/-- `κ = b′ − s′`, the common `D` of the slide triples -/
def κ : ℤ := (P.cB0 : ℤ) - P.cS0

/-- bound for `|D|` of the mirrored blocks: `M = 3N` -/
def M : ℤ := 6 * P.n

end Params

end PowerProducts.FC
