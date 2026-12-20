import Example.VLayout
import Example.Basic

/-!
# Variant search (agent EX) — a discovery tool, NOT a proof

`lake env lean --run research/beautiful/example/VSearch.lean same LO HI`: checks that the default
variant (`VP.ofParams (params n)`, no knob) has the same inventory and pieces as `params n`
(`Slide/Layout.lean`) — a consistency test of the copy in `Example/VLayout.lean`.

`… search LO HI`: for each n, every knob combination (hK ∈ {rule, 0, 1}, cK ∈ {rule, 0..m},
t6K ∈ {rule, 0, 1}, noSw ∈ {false, true}, p odd with p² ≤ n): does the computed tiling
(`Example.exTiles`, greedy + bank of `Example.Basic`) pass the checks of `Tiling n`? Prints the
passing combinations (at most 3 per n) and a summary.
-/

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide PowerProducts.Example

def tilingOKV (V : VP) : Bool :=
  let n := V.n
  let tbl := chosen (sortByD V.Fl) V.Qa V.bank
  let ts := exTiles n (vstart n V.p) (vuse n V.p) V.T3 V.T5 V.T6 V.Q tbl
  -- the switch may be dropped only when the A-run is all fives
  (!V.noSw || V.a == V.F) &&
  permB n ts V.pieces && zeroB ts && balB ts V.pieces

/-- the cover part only: cells and exponents exactly once, zero sums (balance not asked) -/
def coverOKV (V : VP) : Bool :=
  let n := V.n
  let tbl := chosen (sortByD V.Fl) V.Qa V.bank
  let ts := exTiles n (vstart n V.p) (vuse n V.p) V.T3 V.T5 V.T6 V.Q tbl
  (!V.noSw || V.a == V.F) && permB n ts V.pieces && zeroB ts &&
    -- the canonical (unbalanced) inventory as well
    permB n (exTiles n (vstart n V.p) (vuse n V.p) V.T3 V.T5 V.T6 V.Q []) V.pieces

def sameLine (n : ℕ) : Bool :=
  let P := params n
  let V := VP.ofParams P
  V.T3 == P.T3 && V.T5 == P.T5 && V.T6 == P.T6 && V.Q == P.Q && V.Fl == P.Fl && V.bank == P.bank &&
    (V.pieces.map fun q => (q.lhs, q.rhs)) == (P.pieces.map fun q => (q.lhs, q.rhs)) &&
    (oddCols (2 * n)).all fun k => vstart n P.p k == start n k && vuse n P.p k == use n k

def knobs (P : Params) : List VP := Id.run do
  let mut out := []
  let ps := (List.range (Nat.sqrt P.n + 1)).filter fun p => p % 2 == 1 && p * p ≤ P.n
  let ps := if P.n % 4 = 1 then ps else [P.p]
  for hK in [none, some 0, some 1] do
    for cK in none :: (List.range (P.m + 1)).map some do
      for t6K in [none, some 0, some 1] do
        for noSw in [false, true] do
          for p in ps do
            out := out ++ [(⟨P.n, P.σ, P.τ, P.m, P.F, P.H, p, P.tl, hK, cK, t6K, noSw⟩ : VP)]
  return out

def showV (V : VP) : String :=
  s!"hK={V.hK} cK={V.cK} t6K={V.t6K} noSw={V.noSw} p={V.p} (h={V.h} c={V.c} a={V.a} t6={V.t6} K={V.bank.length})"

def main (args : List String) : IO Unit := do
  let mode := args.getD 0 "search"
  let lo := (args.getD 1 "3").toNat!
  let hi := (args.getD 2 "40").toNat!
  for n in List.range' lo (hi + 1 - lo) do
    if mode == "same" then
      if !sameLine n then IO.println s!"DIFFERENT at n = {n}"
    else
      let good := (knobs (params n)).filter tilingOKV
      let cov := (knobs (params n)).filter coverOKV
      IO.println s!"n={n} variants passing: {good.length}; cover-only passing: {cov.length}"
      for V in cov.take 3 do IO.println s!"   cover: {showV V} residual={residual (sortByD V.Fl)} Ds={(sortByD V.Fl).map fun b => wsum 0 b}"
      for V in good.take 3 do IO.println s!"   {showV V}"
  IO.println "done"
