import Slide.Spec

/-!
# Test harness for the slide design (agent LA) — a discovery tool, NOT a proof

`check n : List String` evaluates, for one `n`, every hypothesis of
`solution_of_inventory_unsorted` on the inventory of `Slide/Layout.lean`, and every spec of
`Slide/Spec.lean`, and returns the names of those that fail (`[]` = all hold). Permutations are tested by sorting. `info n` prints
the parameters for comparison with `closure.py` / `parity.py` (exp/beauty-cl).

Nothing in this file is used by any theorem. The `#eval`s are kept small; larger sweeps are run
from the command line (see `Slide/README.md`).
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

def sortNat (l : List ℕ) : List ℕ := l.mergeSort fun a b => decide (a ≤ b)

/-- the exponents of the inventory and the pieces (left side of `hnum`) -/
def numLhs (P : Params) : List ℕ :=
  P.pieces.flatMap Piece.cells ++ (P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap (List.map Prod.fst) ++
    P.pieces.flatMap Piece.exps

/-- uncovered cells and exponents of the board (right side of `hnum`) -/
def numRhs (n : ℕ) : List ℕ := uncoveredU (2 * n) (start n) (use n) ++ frameExps (2 * n)

def absD (b : Block) : ℤ := |wsum 0 b|

/-- the hypotheses of `solution_of_inventory_unsorted`, each as a `Bool` -/
def checks (n : ℕ) : List (String × Bool) :=
  let P := params n
  let cols := oddCols (2 * n)
  let K : ℤ := P.bank.length
  [ ("huse", cols.all fun k => decide (3 ≤ use n k ∧ start n k + use n k ≤ height (2 * n) k)),
    ("l3", P.T3.all fun b => b.length == 3),
    ("l5", P.T5.all fun b => b.length == 5),
    ("l6", P.T6.all fun b => b.length == 6),
    ("l4", P.Q.all fun b => b.length == 4),
    ("c3", P.T3.length == classCount (use n) cols 3),
    ("c5", P.T5.length == classCount (use n) cols 1),
    ("c6", P.T6.length == classCount (use n) cols 2),
    ("hcount", (frameBases (2 * n)).length + (P.pieces.flatMap Piece.cells).length +
        (P.pieces.flatMap Piece.exps).length ==
        2 * (uncoveredU (2 * n) (start n) (use n)).length + (frameExps (2 * n)).length),
    ("hnum", sortNat (numLhs P) == sortNat (numRhs n)),
    ("hexc", (P.pieces.map Piece.excess).sum == 0),
    ("hF", P.Fl.all fun b => ssum b == 0),
    ("hQ", P.Qa.length == P.bank.length),
    ("hK", decide (2 ≤ P.bank.length)),
    ("hM", P.Fl.all fun b => decide (absD b ≤ P.M)),
    ("hsmall", decide (P.M ≤ 10 * K + ((P.Fl.map absD).filter (fun d => decide (d ≤ 10 * K))).sum)),
    ("hpar", (P.Fl.map (wsum 0)).sum % 2 == 0),
    -- the specs of `Slide/Spec.lean` (CoverSpec is "hnum" above, tested by sorting)
    ("CountSpec", decide (CountSpec n)),
    ("PackSpec", decide (PackSpec n)),
    ("BoardSpec", decide (BoardSpec n)),
    ("PositionSpec", decide (PositionSpec n)),
    ("ParitySpec", decide (ParitySpec n)),
    ("BankSpec", decide (BankSpec n)) ]

/-- names of the failing hypotheses (`[]` = all hold) -/
def check (n : ℕ) : List String := ((checks n).filter fun x => !x.2).map Prod.fst

/-- failing `(n, hypotheses)` in `[lo, lo + cnt)` with step `step` -/
def sweep (lo cnt : ℕ) (step : ℕ := 1) : List (ℕ × List String) :=
  ((List.range cnt).map fun i => (lo + step * i, check (lo + step * i))).filter
    fun x => !x.2.isEmpty

/-- the parameters, for comparison with `closure.py -v` / `parity.py` -/
def info (n : ℕ) : String :=
  let P := params n
  s!"n={n} r8={n % 8} σ={P.σ} τ={P.τ} S={P.S} m={P.m} F={P.F} H={P.H} h={P.h} c={P.c} a={P.a} " ++
  s!"x0={P.x0} six={(P.y0 : ℤ) - P.x0} p={P.p} holepair={P.holePairs.length} swap={P.win} " ++
  s!"z={P.z} R1={(P.r1Start, P.r1Len)} R2={(P.r2Start, P.r2Len)} R3={(P.r3Start, P.r3Len)} " ++
  s!"D={P.domStart} R4={(P.r4Start, P.r4Len)} W={(P.wStart, P.wLen)} " ++
  s!"Os={P.Os} Vs={P.Vs} K={P.bank.length} recuts={P.recuts} |P4|={P.pairs4.length}"

/-- one line per `n` in the format of `scripts/slide_crosscheck.py` (which prints the same line
from CL's `closure.py`): parameters, slides, hole pair, window, `z`, and the free runs
`(start, number of elements)` after removing `z` and the hole pair, before the window quad -/
def crossLine (n : ℕ) : String :=
  let P := params n
  let ro : List (ℕ × ℕ) := ((P.r1Pieces.map fun (r : ℕ × ℕ) => (r.1, 2 * r.2)) ++
    [(P.r2Start, P.r2Len), (P.r3Start, P.r3Len), (P.domStart, 2), (P.r4Start, P.r4Len)]).filter
      fun (r : ℕ × ℕ) => r.2 != 0
  let zs := if n % 8 = 2 ∨ n % 8 = 6 then "None" else toString P.z
  s!"{n} m={P.m} F={P.F} H={P.H} h={P.h} c={P.c} a={P.a} x0={P.x0} six={(P.y0 : ℤ) - P.x0} " ++
  s!"holepair={P.holePairs.length} swap={P.win} z={zs} runsO={ro} runsV={[(P.wStart, P.wLen)]}"

/-- `crossLine` for the arguments given on the command line: `lake env lean --run Slide/Test.lean lo cnt [step]` -/
def crossMain (args : List String) : IO Unit := do
  let lo := (args.getD 0 "4096").toNat!
  let cnt := (args.getD 1 "8").toNat!
  let step := (args.getD 2 "1").toNat!
  for i in List.range cnt do
    IO.println (crossLine (lo + step * i))

end PowerProducts.Slide

/-- command line: `lake env lean --run Slide/Test.lean check lo cnt [step]` prints the failing
`(n, hypotheses)`; `… cross lo cnt [step]` prints the cross-check lines -/
def main (args : List String) : IO Unit := do
  match args with
  | "cross" :: r => PowerProducts.Slide.crossMain r
  | "check" :: r =>
      let lo := (r.getD 0 "4096").toNat!
      let cnt := (r.getD 1 "8").toNat!
      let step := (r.getD 2 "1").toNat!
      let mut bad := 0
      for i in List.range cnt do
        let c := PowerProducts.Slide.check (lo + step * i)
        if !c.isEmpty then
          bad := bad + 1
          IO.println s!"FAIL n = {lo + step * i}: {c}"
      IO.println s!"check: n = {lo} + {step}·i, i < {cnt}: {bad} failures"
  | _ => IO.println "usage: (check | cross) lo cnt [step]"
