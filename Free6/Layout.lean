import Slide.Layout

/-!
# The free-sixes variant of the slide design as executable definitions (agent LF)

The slide design (`Slide/Layout.lean`) **without the block of sixes**, without its two window
forms and without slide (t) (Agent N's proposal P1; Agent CL's `research/beautiful/cl/FREE6.md` on
`exp/beauty-cl`). A six is made from the leftovers of the closure: one pair of difference 4
`{w, w + 4}` and one AP block `{x, x + 2, x + 4, x + 6}` (two consecutive O-dominoes), with

    (w + 4) + x + (x + 4) = w + (x + 2) + (x + 6).

Everything that does not involve the sixes is **reused from `Slide/Layout.lean`**: `Params`,
`params n`, `start`, `use`, `sqp`, the flags `ε ι θ zv`, the slides `h`, `c`, `a`, the positions
`x0`, `bLow`, `cS0`, `cB0`, the families `fives`, `aRest`, `cRun`, `oneTriple` (`T3rest`), the runs
R1 (`r1Start`, `r1Len`, `r1Pieces`, `holePairs`), the domino (`domStart`), R4 (`r4Start`, `r4Len`),
the pieces (`z`, `e`, `pieces`), `M`. This file defines only what changes; the definitions live in
the namespace `PowerProducts.Free6` and are applied to `P : Slide.Params` (`r23Len P`, `Os P`, …;
`P.Os` would be the object of the slide design).

Not used here: `t6`, `y0`, `sixes`, `r2Start`, `r2Len`, `r3Start`, `r3Len`, `wStart`, `wLen` of
`Slide/Layout.lean` (except inside `P.z`, which is written `x0 + 8H + 4(c + h + ι − 2H − zv)` there
and equals `x0 + 4·wLen P` here, see `Free6/README.md`).

| chain | block | start | elements |
|---|---|---|---|
| O | A-run `s`; `e` (`ε`); C-run `s′` | `σ` | `a + ε + c` |
| O | **R1** | `r1Start` | `c + 2h + 2ι` |
| O | C-run `b′` | `cB0` | `c` |
| O | **R23** | `r23Start = cB0 + 2c` | `r23Len = (bLow − r23Start)/2` |
| O | A-run `b`; **domino**; fives' `b + 4` | `bLow` | `a − F`, 2, `F` |
| O | **R4**; `N − 1` (`θ`) | `r4Start` | `r4Len`, `θ` |
| V | A-run `v`; `2e` (`ε`) | `2σ` | `a + ε` |
| V | **W**; `z` (`zv`) | `x0` | `wLen = c + h + ι − zv`, `zv` |
| V | C-run `v′`; `N − 2` (`ι`) | `cS0 + cB0` | `c + ι` |
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

variable (P : Params)

/-! ### The two free runs that change -/

/-- R23 starts right above the C-run's `b′` block -/
def r23Start : ℕ := P.cB0 + 2 * P.c

/-- R23 ends at `bLow − 2`; `|R23| = σ − 1 − 3c − ε − 2h − 2ι` -/
def r23Len : ℕ := (P.bLow - r23Start P) / 2

/-- `|W| − zv = c + h + ι − zv`: W (it starts at `x0`) without its top element when that is the
loose exponent -/
def wLen : ℕ := P.c + P.h + P.ι - P.zv

/-! ### The window quad -/

/-- the offset of `x0 − 1` in R23 (in chain steps); its parity is the form of the window quad -/
def q : ℕ := (P.x0 - 1 - r23Start P) / 2

/-- number of O-dominoes before the window quad -/
def oDom0 : ℕ := (P.r1Pieces.map Prod.snd).sum + r23Len P / 2 + 1 + P.r4Len / 2

/-- `win = 1` iff the window quad is used (iff the number of O-dominoes is odd) -/
def win : ℕ := oDom0 P % 2

/-- the window quad, with the bottom V-domino `{x0, x0 + 4}` of W:
`q` even: `{x0, x0 + 4 ‖ x0 − 1, x0 + 5}` (`winLA0 (x0 − 1)`, `D = −7`);
`q` odd: `{x0, x0 + 4 ‖ x0 + 1, x0 + 3}` (`winLA1 (x0 − 3)`, `D = 5`) -/
def windowBlock : Block := if q P % 2 = 0 then winLA0 (P.x0 - 1) else winLA1 (P.x0 - 3)

/-- R23 as even runs `(start, number of dominoes)`: whole, or (window used) the part below the
window, (`q` even) the left-over domino `{x0 + 1, x0 + 3}`, and the part above -/
def r23Pieces : List (ℕ × ℕ) :=
  if win P = 1 then
    if q P % 2 = 0 then
      [(r23Start P, q P / 2), (P.x0 + 1, 1), (P.x0 + 7, r23Len P / 2 - q P / 2 - 2)]
    else [(r23Start P, (q P + 1) / 2), (P.x0 + 5, r23Len P / 2 - (q P + 1) / 2 - 1)]
  else [(r23Start P, r23Len P / 2)]

/-- W as an even run; the window quad takes its bottom domino -/
def wPieces : List (ℕ × ℕ) :=
  if win P = 1 then [(P.x0 + 8, wLen P / 2 - 1)] else [(P.x0, wLen P / 2)]

/-! ### The closure -/

/-- the free O-runs `(start, number of dominoes)` after hole and window -/
def Os : List (ℕ × ℕ) :=
  P.r1Pieces ++ r23Pieces P ++ [(P.domStart, 1)] ++ [(P.r4Start, P.r4Len / 2)]

/-- the free V-runs `(start, number of dominoes)` -/
def Vs : List (ℕ × ℕ) := wPieces P

/-- starts of the AP blocks (two consecutive O-dominoes of one run) -/
def apA : List ℕ := (Os P).flatMap fun r => apStarts r.1 r.2

/-- bottoms of the left-over O-dominoes (one per O-run with an odd number of dominoes) -/
def left2 : List ℕ := (Os P).flatMap fun r => leftover r.1 r.2

/-- bottoms of the ready-made pairs of difference 4: V-dominoes and the hole pair -/
def pairs4 : List ℕ := ((Vs P).flatMap fun r => domBottoms r.1 4 r.2) ++ P.holePairs

/-- number of AP blocks re-cut into two pairs of difference 4 -/
def recuts : ℕ := (P.F + P.H - (pairs4 P).length) / 2

/-- the `F + H` pairs of difference 4 (by their lower elements) for the fives and the sixes:
ready-made pairs first, then the re-cut ones -/
def d4 : List ℕ :=
  (pairs4 P).take (P.F + P.H) ++ ((apA P).take (recuts P)).flatMap fun x => [x, x + 2]

/-- the fives take the first `F` pairs of difference 4 -/
def fivePairs : List ℕ := (d4 P).take P.F

/-- the sixes take the next `H` pairs of difference 4 -/
def sixPairs : List ℕ := (d4 P).drop P.F

/-- the sixes take the first `H` AP blocks that are not re-cut -/
def sixBlocks : List ℕ := ((apA P).drop (recuts P)).take P.H

/-- the bank: starts of the AP blocks that remain -/
def bank : List ℕ := (apA P).drop (recuts P + P.H)

/-- **the free six** of the pair `{w, w + 4}` and the AP block `{x, x + 2, x + 4, x + 6}`:
`{x, w + 4, x + 4 ‖ x + 2, w, x + 6}` in the order `x+, (x+2)−, (w+4)+, w−, (x+6)−, (x+4)+`
(`D = 2 − w`) -/
def freeSix (w x : ℕ) : Block :=
  [(x, true), (x + 2, false), (w + 4, true), (w, false), (x + 6, false), (x + 4, true)]

/-- the sixes -/
def sixes : List Block := List.zipWith freeSix (sixPairs P) (sixBlocks P)

/-- the closing quads that are not AP quads: the window quad, pairs of V-dominoes / hole pair,
pairs of left-over O-dominoes -/
def Qrest : List Block :=
  (if win P = 1 then [windowBlock P] else []) ++ pairUp 4 ((pairs4 P).drop (P.F + P.H)) ++
    pairUp 2 (left2 P)

/-- the bank's quads -/
def Qa : List Block := (bank P).map apBlock

/-- all quads -/
def Q : List Block := Qrest P ++ Qa P

/-! ### The inventory -/

/-- the fives: five `i` uses `s_i, v_i, s_i + v_i + 4` and the `i`-th pair of `fivePairs` -/
def T5 : List Block := P.fives (fivePairs P)

/-- the sixes -/
def T6 : List Block := sixes P

/-- everything that is balanced by mirroring, except the switch triple -/
def core : List Block := P.T3rest ++ T5 P ++ T6 P ++ Qrest P

/-- the A-triple `i = F`, in the order that makes `Σ D` even (as in the slide design) -/
def switch : Block :=
  if (((core P).map (wsum 0)).sum + wsum 0 (tripleBlock P.sF P.vF)) % 2 = 0 then
    tripleBlock P.sF P.vF
  else tripleBlock' P.sF P.vF

/-- the triples -/
def T3 : List Block := switch P :: P.T3rest

/-- the blocks balanced by mirroring (`F` of `solution_of_inventory`) -/
def Fl : List Block := T3 P ++ T5 P ++ T6 P ++ Qrest P

end PowerProducts.Free6
