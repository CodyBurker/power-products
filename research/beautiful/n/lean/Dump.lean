import Free6.Spec

/-!
# Dump of the verified layouts for one `n` (agent N) — a discovery tool, NOT a proof

Evaluates the executable definitions of `Slide/Layout.lean` (exp/slide-lean @ 1d9d65b) and
`Free6/Layout.lean` (exp/free6-lean @ 2307610) and prints every object of the two inventories
as `KEY = value` lines (parsed by `scripts/from_lean.py`). Nothing here is a theorem.

Run (read-only, against a worktree in which `Slide` and `Free6` are built):
  LEAN_PATH=<packages>:<build>/lib/lean lean --run Dump.lean N
-/

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

def sortNat (l : List ℕ) : List ℕ := l.mergeSort fun a b => decide (a ≤ b)
def absD (b : Block) : ℤ := |wsum 0 b|
def pieceStr (p : Piece) : String := s!"({p.lhs}, {p.rhs})"

def slideChecks (n : ℕ) : List (String × Bool) :=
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
    ("hnum", sortNat (P.pieces.flatMap Piece.cells ++
        (P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap (List.map Prod.fst) ++ P.pieces.flatMap Piece.exps) ==
        sortNat (uncoveredU (2 * n) (start n) (use n) ++ frameExps (2 * n))),
    ("hexc", (P.pieces.map Piece.excess).sum == 0),
    ("hF", P.Fl.all fun b => ssum b == 0),
    ("hQ", P.Qa.length == P.bank.length),
    ("hK", decide (2 ≤ P.bank.length)),
    ("hM", P.Fl.all fun b => decide (absD b ≤ P.M)),
    ("hsmall", decide (P.M ≤ 10 * K + ((P.Fl.map absD).filter (fun d => decide (d ≤ 10 * K))).sum)),
    ("hpar", (P.Fl.map (wsum 0)).sum % 2 == 0),
    ("CountSpec", decide (CountSpec n)),
    ("PackSpec", decide (PackSpec n)),
    ("BoardSpec", decide (BoardSpec n)),
    ("PositionSpec", decide (PositionSpec n)),
    ("ParitySpec", decide (ParitySpec n)),
    ("BankSpec", decide (BankSpec n)) ]

open PowerProducts.Free6 in
def free6Checks (n : ℕ) : List (String × Bool) :=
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
    ("hnum", sortNat (P.pieces.flatMap Piece.cells ++
        (T3 P ++ T5 P ++ T6 P ++ Q P).flatMap (List.map Prod.fst) ++ P.pieces.flatMap Piece.exps) ==
        sortNat (uncoveredU (2 * n) (start n) (use n) ++ frameExps (2 * n))),
    ("hexc", (P.pieces.map Piece.excess).sum == 0),
    ("hF", (Fl P).all fun b => ssum b == 0),
    ("hQ", (Qa P).length == (bank P).length),
    ("hK", decide (2 ≤ (bank P).length)),
    ("hM", (Fl P).all fun b => decide (absD b ≤ P.M)),
    ("hsmall", decide (P.M ≤ 10 * K +
        (((Fl P).map absD).filter (fun d => decide (d ≤ 10 * K))).sum)),
    ("hpar", ((Fl P).map (wsum 0)).sum % 2 == 0),
    ("CountSpec", decide (CountSpec n)),
    ("PackSpec", decide (PackSpec n)),
    ("BoardSpec", decide (BoardSpec n)),
    ("PositionSpec6", decide (PositionSpec6 n)),
    ("ParitySpec6", decide (ParitySpec6 n)),
    ("BankSpec6", decide (BankSpec6 n)) ]

def failing (l : List (String × Bool)) : List String := (l.filter fun x => !x.2).map Prod.fst

/-- the greedy hypothesis `hg` of `solution_of_inventory` for `Fl` sorted by decreasing `|D|` -/
def hgOK (Fl : List Block) (K : ℕ) : Bool :=
  let rec go : List ℤ → Bool
    | [] => true
    | d :: r => decide (d ≤ 10 * (K : ℤ) + r.sum) && go r
  go ((sortByD Fl).map absD)

/-- do the rules give a solution at `n` by `solution_of_inventory`? (its hypotheses, with `hg`
tested directly instead of the sufficient condition `hsmall`; the specs are not required) -/
def works (l : List (String × Bool)) (hg : Bool) : Bool :=
  hg && (l.take 17).all fun x => x.2 || x.1 == "hsmall"

def dump (n : ℕ) : IO Unit := do
  let P := params n
  let cols := oddCols (2 * n)
  let p (k : String) (v : String) : IO Unit := IO.println s!"{k} = {v}"
  p "n" s!"{n}"
  p "sigma" s!"{P.σ}"; p "tau" s!"{P.τ}"; p "S" s!"{P.S}"
  p "m" s!"{P.m}"; p "F" s!"{P.F}"; p "H" s!"{P.H}"; p "p" s!"{P.p}"; p "tl" s!"{P.tl}"
  p "eps" s!"{P.ε}"; p "iota" s!"{P.ι}"; p "theta" s!"{P.θ}"; p "zv" s!"{P.zv}"
  p "h" s!"{P.h}"; p "c" s!"{P.c}"; p "a" s!"{P.a}"
  p "x0" s!"{P.x0}"; p "bLow" s!"{P.bLow}"; p "cS0" s!"{P.cS0}"; p "cB0" s!"{P.cB0}"
  p "sF" s!"{P.sF}"; p "vF" s!"{P.vF}"; p "e" s!"{P.e}"; p "z" s!"{P.z}"; p "sq" s!"{P.sq}"
  p "holeOff" s!"{P.holeOff}"; p "M" s!"{P.M}"
  p "cols" s!"{cols.map fun k => (k, height (2 * n) k, start n k, use n k)}"
  p "frameExps" s!"{frameExps (2 * n)}"
  p "uncovered" s!"{uncoveredU (2 * n) (start n) (use n)}"
  p "pieces" s!"{P.pieces.map pieceStr}"
  p "r1" s!"{(P.r1Start, P.r1Len)}"; p "r1Pieces" s!"{P.r1Pieces}"; p "holePairs" s!"{P.holePairs}"
  p "dom" s!"{P.domStart}"; p "r4" s!"{(P.r4Start, P.r4Len)}"
  p "aRest" s!"{P.aRest}"; p "cRun" s!"{P.cRun}"
  -- the slide design
  p "S.t6" s!"{P.t6}"; p "S.y0" s!"{P.y0}"
  p "S.r2" s!"{(P.r2Start, P.r2Len)}"; p "S.r3" s!"{(P.r3Start, P.r3Len)}"
  p "S.W" s!"{(P.wStart, P.wLen)}"
  p "S.oDom0" s!"{P.oDom0}"; p "S.win" s!"{P.win}"; p "S.windowBlock" s!"{P.windowBlock}"
  p "S.r3Pieces" s!"{P.r3Pieces}"; p "S.wPieces" s!"{P.wPieces}"
  p "S.Os" s!"{P.Os}"; p "S.Vs" s!"{P.Vs}"; p "S.apA" s!"{P.apA}"; p "S.left2" s!"{P.left2}"
  p "S.pairs4" s!"{P.pairs4}"; p "S.recuts" s!"{P.recuts}"; p "S.fivePairs" s!"{P.fivePairs}"
  p "S.bank" s!"{P.bank}"
  p "S.switch" s!"{P.switch}"
  p "S.T3" s!"{P.T3}"; p "S.T5" s!"{P.T5}"; p "S.T6" s!"{P.T6}"
  p "S.Qrest" s!"{P.Qrest}"; p "S.Qa" s!"{P.Qa}"
  p "S.fail" s!"{failing (slideChecks n)}"
  -- the free-sixes variant
  p "F.r23" s!"{(Free6.r23Start P, Free6.r23Len P)}"; p "F.W" s!"{(P.x0, Free6.wLen P)}"
  p "F.q" s!"{Free6.q P}"; p "F.oDom0" s!"{Free6.oDom0 P}"; p "F.win" s!"{Free6.win P}"
  p "F.windowBlock" s!"{Free6.windowBlock P}"
  p "F.r23Pieces" s!"{Free6.r23Pieces P}"; p "F.wPieces" s!"{Free6.wPieces P}"
  p "F.Os" s!"{Free6.Os P}"; p "F.Vs" s!"{Free6.Vs P}"; p "F.apA" s!"{Free6.apA P}"
  p "F.left2" s!"{Free6.left2 P}"; p "F.pairs4" s!"{Free6.pairs4 P}"
  p "F.recuts" s!"{Free6.recuts P}"; p "F.d4" s!"{Free6.d4 P}"
  p "F.fivePairs" s!"{Free6.fivePairs P}"; p "F.sixPairs" s!"{Free6.sixPairs P}"
  p "F.sixBlocks" s!"{Free6.sixBlocks P}"; p "F.bank" s!"{Free6.bank P}"
  p "F.switch" s!"{Free6.switch P}"
  p "F.T3" s!"{Free6.T3 P}"; p "F.T5" s!"{Free6.T5 P}"; p "F.T6" s!"{Free6.T6 P}"
  p "F.Qrest" s!"{Free6.Qrest P}"; p "F.Qa" s!"{Free6.Qa P}"
  p "F.fail" s!"{failing (free6Checks n)}"

def main (args : List String) : IO Unit := do
  match args with
  | "fail" :: lo :: hi :: _ =>
      for n in List.range' lo.toNat! (hi.toNat! + 1 - lo.toNat!) do
        IO.println s!"{n} slide={failing (slideChecks n)} free6={failing (free6Checks n)}"
  | "work" :: lo :: hi :: _ =>
      for n in List.range' lo.toNat! (hi.toNat! + 1 - lo.toNat!) do
        let P := params n
        let s := works (slideChecks n) (hgOK P.Fl P.bank.length)
        let f := works (free6Checks n) (hgOK (Free6.Fl P) (Free6.bank P).length)
        IO.println s!"{n} slide={s} free6={f} slideFail={failing (slideChecks n)} free6Fail={failing (free6Checks n)}"
  | a :: _ => dump a.toNat!
  | _ => IO.println "usage: N | fail LO HI | work LO HI"
