import Free6.Spec

/-!
# Test harness for the free-sixes variant (agent LF) — a discovery tool, NOT a proof

`check n : List String` evaluates, for one `n`, every hypothesis of
`solution_of_inventory_unsorted` on the inventory of `Free6/Layout.lean`, and every spec of
`Free6/Spec.lean` (with the three board specs of `Slide/Spec.lean`), and returns the names of
those that fail (`[]` = all hold). Permutations are tested by sorting. `crossLine n` prints the
parameters for comparison with Agent N's `build(n, free6=True)` (`scripts/free6_crosscheck.py`).

Nothing in this file is used by any theorem. Sweeps are run from the command line
(see `Free6/README.md`), at most 128 values of `n` per process.
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

def sortNat (l : List ℕ) : List ℕ := l.mergeSort fun a b => decide (a ≤ b)

/-- the exponents of the inventory and the pieces (left side of `hnum`) -/
def numLhs (P : Params) : List ℕ :=
  P.pieces.flatMap Piece.cells ++ (T3 P ++ T5 P ++ T6 P ++ Q P).flatMap (List.map Prod.fst) ++
    P.pieces.flatMap Piece.exps

/-- uncovered cells and exponents of the board (right side of `hnum`) -/
def numRhs (n : ℕ) : List ℕ := uncoveredU (2 * n) (start n) (use n) ++ frameExps (2 * n)

def absD (b : Block) : ℤ := |wsum 0 b|

/-- the hypotheses of `solution_of_inventory_unsorted`, each as a `Bool`, then the specs -/
def checks (n : ℕ) : List (String × Bool) :=
  let P := params n
  let cols := oddCols (2 * n)
  let K : ℤ := (bank P).length
  [ ("huse", cols.all fun k => decide (3 ≤ use n k ∧ start n k + use n k ≤ height (2 * n) k)),
    ("l3", (T3 P).all fun b => b.length == 3),
    ("l5", (T5 P).all fun b => b.length == 5),
    ("l6", (T6 P).all fun b => b.length == 6),
    ("l4", (Q P).all fun b => b.length == 4),
    ("c3", (T3 P).length == classCount (use n) cols 3),
    ("c5", (T5 P).length == classCount (use n) cols 1),
    ("c6", (T6 P).length == classCount (use n) cols 2),
    ("hcount", (frameBases (2 * n)).length + (P.pieces.flatMap Piece.cells).length +
        (P.pieces.flatMap Piece.exps).length ==
        2 * (uncoveredU (2 * n) (start n) (use n)).length + (frameExps (2 * n)).length),
    ("hnum", sortNat (numLhs P) == sortNat (numRhs n)),
    ("hexc", (P.pieces.map Piece.excess).sum == 0),
    ("hF", (Fl P).all fun b => ssum b == 0),
    ("hQ", (Qa P).length == (bank P).length),
    ("hK", decide (2 ≤ (bank P).length)),
    ("hM", (Fl P).all fun b => decide (absD b ≤ P.M)),
    ("hsmall", decide (P.M ≤ 10 * K +
        (((Fl P).map absD).filter (fun d => decide (d ≤ 10 * K))).sum)),
    ("hpar", ((Fl P).map (wsum 0)).sum % 2 == 0),
    -- the specs (CoverSpec6 is "hnum" above, tested by sorting)
    ("CountSpec", decide (CountSpec n)),
    ("PackSpec", decide (PackSpec n)),
    ("BoardSpec", decide (BoardSpec n)),
    ("PositionSpec6", decide (PositionSpec6 n)),
    ("ParitySpec6", decide (ParitySpec6 n)),
    ("BankSpec6", decide (BankSpec6 n)),
    -- consistency of the reused `P.z` with the layout of this variant
    ("z", P.zv == 0 || P.z == P.x0 + 4 * wLen P) ]

/-- names of the failing hypotheses (`[]` = all hold) -/
def check (n : ℕ) : List String := ((checks n).filter fun x => !x.2).map Prod.fst

/-- the parameters and margins of one `n` -/
def info (n : ℕ) : String :=
  let P := params n
  s!"n={n} r16={n % 16} σ={P.σ} τ={P.τ} S={P.S} m={P.m} F={P.F} H={P.H} h={P.h} c={P.c} a={P.a} " ++
  s!"x0={P.x0} bLow={P.bLow} q={q P} win={win P} p={P.p} holepair={P.holePairs.length} z={P.z} " ++
  s!"R1={(P.r1Start, P.r1Len)} R23={(r23Start P, r23Len P)} D={P.domStart} " ++
  s!"R4={(P.r4Start, P.r4Len)} W={(P.x0, wLen P)} Os={Os P} Vs={Vs P} |P4|={(pairs4 P).length} " ++
  s!"|apA|={(apA P).length} recuts={recuts P} K={(bank P).length}"

/-- one line per `n` in the format of `scripts/free6_crosscheck.py` (which prints the same line
from Agent N's `build(n, free6=True)`): parameters, hole pair, window quad (0 = none, 1 =
`{x0, x0+4 ‖ x0+1, x0+3}`, 2 = `{x0, x0+4 ‖ x0−1, x0+5}`), `z`, number of re-cuts, and the free
runs `(start, number of elements)` after removing `z` and the hole pair, before the window -/
def crossLine (n : ℕ) : String :=
  let P := params n
  let ro : List (ℕ × ℕ) := ((P.r1Pieces.map fun (r : ℕ × ℕ) => (r.1, 2 * r.2)) ++
    [(r23Start P, r23Len P), (P.domStart, 2), (P.r4Start, P.r4Len)]).filter
      fun (r : ℕ × ℕ) => r.2 != 0
  let zs := if n % 8 = 2 ∨ n % 8 = 6 then "None" else toString P.z
  let form := if win P = 1 then (if q P % 2 = 1 then 1 else 2) else 0
  s!"{n} m={P.m} F={P.F} H={P.H} h={P.h} c={P.c} a={P.a} x0={P.x0} " ++
  s!"holepair={P.holePairs.length} window={form} z={zs} recut={recuts P} " ++
  s!"runsO={ro} runsV={[(P.x0, wLen P)]}"

end PowerProducts.Free6

/-- command line: `lake env lean --run Free6/Test.lean check lo cnt [step]` prints the failing
`(n, hypotheses)`; `… cross lo cnt [step]` prints the cross-check lines; `… info n` one `n` -/
def main (args : List String) : IO Unit := do
  match args with
  | "info" :: r => IO.println (PowerProducts.Free6.info (r.getD 0 "4096").toNat!)
  | "cross" :: r =>
      let lo := (r.getD 0 "4096").toNat!
      let cnt := (r.getD 1 "8").toNat!
      let step := (r.getD 2 "1").toNat!
      for i in List.range cnt do
        IO.println (PowerProducts.Free6.crossLine (lo + step * i))
  | "check" :: r =>
      let lo := (r.getD 0 "4096").toNat!
      let cnt := (r.getD 1 "8").toNat!
      let step := (r.getD 2 "1").toNat!
      let mut bad := 0
      for i in List.range cnt do
        let c := PowerProducts.Free6.check (lo + step * i)
        if !c.isEmpty then
          bad := bad + 1
          IO.println s!"FAIL n = {lo + step * i}: {c}"
      IO.println s!"check: n = {lo} + {step}·i, i < {cnt}: {bad} failures"
  | _ => IO.println "usage: (check | cross) lo cnt [step] | info n"
