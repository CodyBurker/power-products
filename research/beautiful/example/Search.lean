import Example.Basic
import Slide.Spec
import Free6.Spec

/-!
# Search for small worked examples (agent EX) — a discovery tool, NOT a proof

For each `n`, version `slide` (`Slide/Layout.lean`) or `free6` (`Free6/Layout.lean`), with the
EXACT Lean definitions (`params n`, `start n`, `use n`, the inventories `T3 T5 T6 Q`, `Fl`, `Qa`,
`bank`, `pieces`), it reports:

* `H`: the hypotheses of `TileFrame.solution_of_inventory_unsorted` that fail, with `M = 6n`
  (as instantiated by the general proof) — `hsmall6n` — and separately `hsmallMax` with the
  smallest admissible `M` (= max |D| of `Fl`), and `hg` = the greedy hypothesis of
  `solution_of_inventory` on `sortByD Fl` (what `greedy_of_sorted` is used to establish);
* `T`: whether the computed tiling (`Example.exTiles`, greedy + bank as functions) passes the
  four checks of `Tiling n` (`permB`, `zeroB`, `balB`);
* `why`: the first failing field of `Position`/`Parity` (resp. `Position6`/`Parity6`).

Usage: `lake env lean --run research/beautiful/example/Search.lean (slide|free6) LO HI`
-/

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide PowerProducts.Example

namespace EXSearch

def sortNat (l : List ℕ) : List ℕ := l.mergeSort fun a b => decide (a ≤ b)
def absD (b : Block) : ℤ := |wsum 0 b|

structure Inv where
  n : ℕ
  T3 : List Block
  T5 : List Block
  T6 : List Block
  Q : List Block
  Fl : List Block
  Qa : List Block
  bank : List ℕ
  pieces : List Piece

def slideInv (n : ℕ) : Inv :=
  let P := params n
  ⟨n, P.T3, P.T5, P.T6, P.Q, P.Fl, P.Qa, P.bank, P.pieces⟩

def free6Inv (n : ℕ) : Inv :=
  let P := params n
  ⟨n, Free6.T3 P, Free6.T5 P, Free6.T6 P, Free6.Q P, Free6.Fl P, Free6.Qa P, Free6.bank P, P.pieces⟩

def hypChecks (I : Inv) : List (String × Bool) :=
  let n := I.n
  let cols := oddCols (2 * n)
  let K : ℤ := I.bank.length
  let numL := I.pieces.flatMap Piece.cells ++ (I.T3 ++ I.T5 ++ I.T6 ++ I.Q).flatMap (List.map Prod.fst) ++
    I.pieces.flatMap Piece.exps
  let numR := uncoveredU (2 * n) (start n) (use n) ++ frameExps (2 * n)
  let Ds := I.Fl.map absD
  let Mx : ℤ := Ds.foldl max 0
  let Fs := sortByD I.Fl
  let ls := Fs.map absD
  [ ("huse", cols.all fun k => decide (3 ≤ use n k ∧ start n k + use n k ≤ height (2 * n) k)),
    ("l3", I.T3.all fun b => b.length == 3),
    ("l5", I.T5.all fun b => b.length == 5),
    ("l6", I.T6.all fun b => b.length == 6),
    ("l4", I.Q.all fun b => b.length == 4),
    ("c3", I.T3.length == classCount (use n) cols 3),
    ("c5", I.T5.length == classCount (use n) cols 1),
    ("c6", I.T6.length == classCount (use n) cols 2),
    ("hcount", (frameBases (2 * n)).length + (I.pieces.flatMap Piece.cells).length +
        (I.pieces.flatMap Piece.exps).length ==
        2 * (uncoveredU (2 * n) (start n) (use n)).length + (frameExps (2 * n)).length),
    ("hnum", sortNat numL == sortNat numR),
    ("hexc", (I.pieces.map Piece.excess).sum == 0),
    ("hF", I.Fl.all fun b => ssum b == 0),
    ("hsplit", sortNat ((I.Fl ++ I.Qa).flatMap (List.map Prod.fst)) ==
        sortNat ((I.T3 ++ I.T5 ++ I.T6 ++ I.Q).flatMap (List.map Prod.fst))),
    ("hK", decide (2 ≤ I.bank.length)),
    ("hpar", (I.Fl.map (wsum 0)).sum % 2 == 0),
    ("hM6n", Ds.all fun d => decide (d ≤ 6 * (n : ℤ))),
    ("hsmall6n", decide (6 * (n : ℤ) ≤ 10 * K + (Ds.filter (fun d => decide (d ≤ 10 * K))).sum)),
    ("hsmallMax", decide (Mx ≤ 10 * K + (Ds.filter (fun d => decide (d ≤ 10 * K))).sum)),
    ("hg", (List.range ls.length).all fun i =>
        decide (ls.getD i 0 ≤ 10 * K + (ls.drop (i + 1)).sum)) ]

/-- the computed tiling (greedy on `sortByD Fl`, bank, assignment) passes the checks of `Tiling` -/
def tilingOK (I : Inv) : Bool :=
  let n := I.n
  let tbl := chosen (sortByD I.Fl) I.Qa I.bank
  let ts := exTiles n (start n) (use n) I.T3 I.T5 I.T6 I.Q tbl
  permB n ts I.pieces && zeroB ts && balB ts I.pieces

def whySlide (n : ℕ) : List String :=
  let P := params n
  let l : List (String × Bool) :=
    [ ("c_pos", decide (1 ≤ P.c)), ("F_lt_a", decide (P.F + 1 ≤ P.a)),
      ("r2", decide (P.r2Start ≤ P.y0)), ("r3", decide (P.r3Start + 8 ≤ P.bLow)),
      ("r4", decide (P.r4Start ≤ 2 * P.n + 1 - 2 * P.θ)),
      ("w", decide (2 * P.H + P.zv + 2 ≤ P.c + P.h + P.ι)),
      ("sq", decide (P.ε = 1 → P.r1Start ≤ P.sq)),
      ("pairs", decide (P.F ≤ P.pairs4.length + 2 * P.apA.length)),
      ("par.r1", P.r1Len % 2 == P.ε), ("par.r2", P.r2Len % 2 == 0), ("par.r3", P.r3Len % 2 == 0),
      ("par.r4", P.r4Len % 2 == 0), ("par.w", P.wLen % 2 == 0),
      ("par.quads", (P.oDom0 + P.wLen / 2 + P.holePairs.length + P.F) % 2 == 0),
      ("bank.K>=2", decide (2 ≤ P.bank.length)) ]
  (l.filter fun x => !x.2).map Prod.fst

def whyFree6 (n : ℕ) : List String :=
  let P := params n
  open Free6 in
  let l : List (String × Bool) :=
    [ ("c_pos", decide (1 ≤ P.c)), ("F_lt_a", decide (P.F + 1 ≤ P.a)),
      ("r23", decide (r23Start P + 1 ≤ P.x0)), ("room", decide (P.x0 + 7 ≤ P.bLow)),
      ("r4", decide (P.r4Start ≤ 2 * P.n + 1 - 2 * P.θ)),
      ("w", decide (2 * P.H + P.zv + 2 ≤ P.c + P.h + P.ι)),
      ("sq", decide (P.ε = 1 → P.r1Start ≤ P.sq)),
      ("pairs", decide (P.F + P.H ≤ (pairs4 P).length + 2 * (apA P).length)),
      ("blocks", decide (recuts P + P.H ≤ (apA P).length)),
      ("par.r1", P.r1Len % 2 == P.ε), ("par.r23", r23Len P % 2 == 0),
      ("par.r4", P.r4Len % 2 == 0), ("par.w", wLen P % 2 == 0),
      ("par.quads", (oDom0 P + wLen P / 2 + P.holePairs.length + P.F + P.H) % 2 == 0),
      ("bank.K>=2", decide (2 ≤ (bank P).length)) ]
  (l.filter fun x => !x.2).map Prod.fst

def line (ver : String) (n : ℕ) : String :=
  let I := if ver = "free6" then free6Inv n else slideInv n
  let bad := ((hypChecks I).filter fun x => !x.2).map Prod.fst
  let why := if ver = "free6" then whyFree6 n else whySlide n
  let P := params n
  s!"{ver} n={n} r8={n % 8} m={P.m} F={P.F} H={P.H} S={P.S} h={P.h} c={P.c} a={P.a} K={I.bank.length} " ++
  s!"tiling={if tilingOK I then "OK" else "FAIL"} hypsFail={bad} why={why}"

end EXSearch

/-- which optional steps are active at `n` (slide version), for passing `n`:
`lean --run … Search.lean`-independent entry point `flagsMain` is used via `FLAGS=1` -/
def EXSearch.flags (ver : String) (n : ℕ) : String :=
  let P := params n
  let I := if ver = "free6" then EXSearch.free6Inv n else EXSearch.slideInv n
  let win := if ver = "free6" then Free6.win P else P.win
  let rec_ := if ver = "free6" then Free6.recuts P else P.recuts
  let sw := (P.core.map (wsum 0)).sum + wsum 0 (tripleBlock P.sF P.vF)
  let swActive := if ver = "free6" then
      decide (Free6.switch P ≠ tripleBlock P.sF P.vF) else decide (P.switch ≠ tripleBlock P.sF P.vF)
  let _ := sw
  s!"{ver} n={n} ok={EXSearch.tilingOK I} r8={n % 8} h={P.h} t6={P.t6} win={win} recut={rec_} square={P.ε} " ++
  s!"holepair={P.holePairs.length} oneTriple={P.ι} zv={P.zv} theta={P.θ} two^t={if n % 8 = 6 then 1 else 0} " ++
  s!"switch={if swActive then 1 else 0} F={P.F} H={P.H} K={I.bank.length}"

def main (args : List String) : IO Unit := do
  let ver := args.getD 0 "slide"
  let lo := (args.getD 1 "3").toNat!
  let hi := (args.getD 2 "40").toNat!
  for n in List.range' lo (hi + 1 - lo) do
    if args.getD 3 "" == "flags" then IO.println (EXSearch.flags ver n)
    else IO.println (EXSearch.line ver n)

