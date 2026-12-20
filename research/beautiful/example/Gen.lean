import Example.Basic
import Slide.Main
import Free6.Layout

/-!
# Generator of the verified example files `Example/<Ver><n>.lean` (agent EX) — a tool, not a proof

`lake env lean --run research/beautiful/example/Gen.lean (slide|free6) N OUT.lean`

evaluates the EXACT Lean rules (`params N`, `start N`, `use N`, the inventory of
`Slide/Layout.lean` resp. `Free6/Layout.lean`, `TileFrame.assign`, the greedy/bank functions of
`Example/Basic.lean`) and writes a Lean file that displays every intermediate object as an explicit
literal and states, as kernel-checked theorems, that each literal IS the output of the rules.
The generator itself is untrusted: if it printed anything wrong, the generated file would not
build. Nothing it computes is used without such a theorem.
-/

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide PowerProducts.Example

namespace EXGen

def showB (b : Block) : String := toString b
def showBs (bs : List Block) : String :=
  "[" ++ ", ".intercalate (bs.map showB) ++ "]"
def showPiece (p : Piece) : String :=
  s!"⟨{p.lhs}, {p.rhs}, {p.dl}, {p.dr}⟩"

structure Inv where
  T3 : List Block
  T5 : List Block
  T6 : List Block
  Q : List Block
  Qrest : List Block
  Fl : List Block
  Qa : List Block
  bank : List ℕ
  /-- Lean expressions (in terms of `PN`) for these fields -/
  ex : String → String
  /-- layout numbers: name, Lean expression, value -/
  nums : List (String × String × ℕ)
  /-- layout lists of numbers -/
  lists : List (String × String × List ℕ)
  /-- layout lists of pairs -/
  runs : List (String × String × List (ℕ × ℕ))

def slideInv (P : Params) : Inv where
  T3 := P.T3
  T5 := P.T5
  T6 := P.T6
  Q := P.Q
  Qrest := P.Qrest
  Fl := P.Fl
  Qa := P.Qa
  bank := P.bank
  ex := fun f => s!"PN.{f}"
  nums := [("σ", "PN.σ", P.σ), ("τ", "PN.τ", P.τ), ("S", "PN.S", P.S), ("m", "PN.m", P.m),
    ("F", "PN.F", P.F), ("H", "PN.H", P.H), ("p", "PN.p", P.p), ("ε", "PN.ε", P.ε),
    ("ι", "PN.ι", P.ι), ("θ", "PN.θ", P.θ), ("zv", "PN.zv", P.zv), ("h", "PN.h", P.h),
    ("c", "PN.c", P.c), ("a", "PN.a", P.a), ("x0", "PN.x0", P.x0), ("bLow", "PN.bLow", P.bLow),
    ("t6", "PN.t6", P.t6), ("y0", "PN.y0", P.y0), ("cS0", "PN.cS0", P.cS0),
    ("cB0", "PN.cB0", P.cB0), ("sF", "PN.sF", P.sF), ("vF", "PN.vF", P.vF),
    ("r1Start", "PN.r1Start", P.r1Start), ("r1Len", "PN.r1Len", P.r1Len),
    ("r2Start", "PN.r2Start", P.r2Start), ("r2Len", "PN.r2Len", P.r2Len),
    ("r3Start", "PN.r3Start", P.r3Start), ("r3Len", "PN.r3Len", P.r3Len),
    ("domStart", "PN.domStart", P.domStart), ("r4Start", "PN.r4Start", P.r4Start),
    ("r4Len", "PN.r4Len", P.r4Len), ("wStart", "PN.wStart", P.wStart), ("wLen", "PN.wLen", P.wLen),
    ("sq", "PN.sq", P.sq), ("holeOff", "PN.holeOff", P.holeOff), ("oDom0", "PN.oDom0", P.oDom0),
    ("win", "PN.win", P.win), ("recuts", "PN.recuts", P.recuts), ("z", "PN.z", P.z),
    ("e", "PN.e", P.e)]
  lists := [("holePairs", "PN.holePairs", P.holePairs), ("apA", "PN.apA", P.apA),
    ("left2", "PN.left2", P.left2), ("pairs4", "PN.pairs4", P.pairs4),
    ("fivePairs", "PN.fivePairs", P.fivePairs), ("bank", "PN.bank", P.bank)]
  runs := [("r1Pieces", "PN.r1Pieces", P.r1Pieces), ("r3Pieces", "PN.r3Pieces", P.r3Pieces),
    ("wPieces", "PN.wPieces", P.wPieces), ("Os", "PN.Os", P.Os), ("Vs", "PN.Vs", P.Vs)]

def free6Inv (P : Params) : Inv where
  T3 := Free6.T3 P
  T5 := Free6.T5 P
  T6 := Free6.T6 P
  Q := Free6.Q P
  Qrest := Free6.Qrest P
  Fl := Free6.Fl P
  Qa := Free6.Qa P
  bank := Free6.bank P
  ex := fun f => s!"Free6.{f} PN"
  nums := [("σ", "PN.σ", P.σ), ("τ", "PN.τ", P.τ), ("S", "PN.S", P.S), ("m", "PN.m", P.m),
    ("F", "PN.F", P.F), ("H", "PN.H", P.H), ("p", "PN.p", P.p), ("ε", "PN.ε", P.ε),
    ("ι", "PN.ι", P.ι), ("θ", "PN.θ", P.θ), ("zv", "PN.zv", P.zv), ("h", "PN.h", P.h),
    ("c", "PN.c", P.c), ("a", "PN.a", P.a), ("x0", "PN.x0", P.x0), ("bLow", "PN.bLow", P.bLow),
    ("cS0", "PN.cS0", P.cS0), ("cB0", "PN.cB0", P.cB0), ("sF", "PN.sF", P.sF),
    ("vF", "PN.vF", P.vF), ("r1Start", "PN.r1Start", P.r1Start), ("r1Len", "PN.r1Len", P.r1Len),
    ("r23Start", "Free6.r23Start PN", Free6.r23Start P),
    ("r23Len", "Free6.r23Len PN", Free6.r23Len P),
    ("domStart", "PN.domStart", P.domStart), ("r4Start", "PN.r4Start", P.r4Start),
    ("r4Len", "PN.r4Len", P.r4Len), ("wLen", "Free6.wLen PN", Free6.wLen P),
    ("q", "Free6.q PN", Free6.q P),
    ("sq", "PN.sq", P.sq), ("holeOff", "PN.holeOff", P.holeOff),
    ("oDom0", "Free6.oDom0 PN", Free6.oDom0 P), ("win", "Free6.win PN", Free6.win P),
    ("recuts", "Free6.recuts PN", Free6.recuts P), ("z", "PN.z", P.z), ("e", "PN.e", P.e)]
  lists := [("holePairs", "PN.holePairs", P.holePairs), ("apA", "Free6.apA PN", Free6.apA P),
    ("left2", "Free6.left2 PN", Free6.left2 P), ("pairs4", "Free6.pairs4 PN", Free6.pairs4 P),
    ("d4", "Free6.d4 PN", Free6.d4 P), ("fivePairs", "Free6.fivePairs PN", Free6.fivePairs P),
    ("sixPairs", "Free6.sixPairs PN", Free6.sixPairs P),
    ("sixBlocks", "Free6.sixBlocks PN", Free6.sixBlocks P),
    ("bank", "Free6.bank PN", Free6.bank P)]
  runs := [("r1Pieces", "PN.r1Pieces", P.r1Pieces),
    ("r23Pieces", "Free6.r23Pieces PN", Free6.r23Pieces P),
    ("wPieces", "Free6.wPieces PN", Free6.wPieces P), ("Os", "Free6.Os PN", Free6.Os P),
    ("Vs", "Free6.Vs PN", Free6.Vs P)]

def zipIdxSorted (l : List Block) : List ℕ :=
  ((l.zipIdx).mergeSort (List.zipIdxLE leD)).map (·.2)

/-- all sign vectors of length `k` (lexicographic, `-1` first) -/
def allSigns : ℕ → List (List ℤ)
  | 0 => [[]]
  | k + 1 => (allSigns k).flatMap fun l => [(-1) :: l, 1 :: l]

/-- signs for `Fs` (exhaustive search) such that the bank (`K` quads) can pay the rest exactly
(`K = 0`: rest 0; `K = 1`: rest a coin; `K ≥ 2`: even, `|rest| ≤ 10K`) -/
def searchSigns (Fs : List Block) (K : ℕ) : Option (List ℤ) :=
  (allSigns Fs.length).find? fun sg =>
    let t := -((List.zipWith orientB sg Fs).map (wsum 0)).sum
    if K = 0 then t == 0
    else if K = 1 then [0, 6, -6, 8, -8, 10, -10].contains t
    else t % 2 == 0 && decide (|t| ≤ 10 * (K : ℤ))

def gen (ver : String) (n : ℕ) (signVariant : Bool := false) : String := Id.run do
  let P := params n
  let I := if ver = "free6" then free6Inv P else slideInv P
  let modName := (if ver = "free6" then "Free6_" else "Slide") ++ toString n ++
    (if signVariant then "_signs" else "")
  let N2 := 2 * n
  let sq := Nat.sqrt n
  let cols := oddCols N2
  let colsD := cols.map fun k => (k, start n k, use n k)
  let canon := cols.map fun k => assign (use n) cols I.T3 I.T5 I.T6 I.Q k
  let Fs := sortByD I.Fl
  let idx := zipIdxSorted I.Fl
  let sgV := (searchSigns Fs I.bank.length).getD []
  let resV := -((List.zipWith orientB sgV Fs).map (wsum 0)).sum
  let csV := if I.bank.length = 1 then [resV] else bankCoins I.bank.length resV
  let tbl := if signVariant then chosenWith sgV csV Fs I.Qa I.bank else chosen Fs I.Qa I.bank
  let final := cols.map fun k => finalBlocks n (use n) I.T3 I.T5 I.T6 I.Q tbl k
  let ts := exTiles n (start n) (use n) I.T3 I.T5 I.T6 I.Q tbl
  let T : List Piece := ts.map Tile.toPiece ++ P.pieces
  let lhs := T.flatMap Piece.lhs
  let rhs := T.flatMap Piece.rhs
  let ok := permB n ts P.pieces && zeroB ts && balB ts P.pieces
  let pf := if ver = "free6" then "Free6/Layout.lean" else "Slide/Layout.lean"
  let mut s := ""
  s := s ++ s!"import Example.Basic\nimport Slide.Main\n" ++
    (if ver = "free6" then "import Free6.Layout\n" else "") ++ "\n"
  s := s ++ s!"/-!\n# Verified worked example: n = {n}, {ver} version (`{pf}`), " ++
    (if signVariant then "VARIANT (balance signs by search)\n\n" ++
      "**VARIANT.** Everything up to the inventory, the order `FsD` and the placement is the EXACT rules.\n" ++
      "The balance is not the greedy's: the greedy (`signs_eq`) leaves `residual_eq` to a bank of\n" ++
      "`bank_length` AP quads, which cannot pay it; instead the mirror signs `signsD` were found by\n" ++
      "exhaustive search (`Gen.searchSigns`) so that the bank pays the rest exactly. Same tiles, same\n" ++
      "mirroring mechanism, different sign choice.\n\n" else "EXACT rules\n\n") ++
    s!"GENERATED by `research/beautiful/example/Gen.lean {ver} {n}` (agent EX, M4a). Every displayed\n" ++
    "literal below is tied to the rules by a kernel-checked theorem (`decide`/`rfl`, kernel only; no\n" ++
    "native evaluation). The chain:\n\n" ++
    s!"* `params_eq`: `params {n} = PN` (the eight parameters);\n" ++
    s!"* `start_eq`, `use_eq`, `columns_eq`: the columns (odd parts `k`, start level, usable height);\n" ++
    "* `layout_nums`, `layout_lists`, `layout_runs`: the layout quantities (slides, runs, closure);\n" ++
    "* `T3_eq`, `T5_eq`, `T6_eq`, `Q_eq`, `Qrest_eq`, `Fl_eq`, `Qa_eq`, `bank_eq`, `pieces_eq`: the\n" ++
    "  inventory is the construction's inventory;\n" ++
    "* `placement_eq`: `TileFrame.assign` (head tile by usable height mod 4, then quads) puts these\n" ++
    "  canonical blocks on the columns;\n" ++
    "* `Fs_eq`: `sortByD Fl` (the order of `solution_of_inventory_unsorted`) is `FsD`;\n" ++
    "* `signs_eq`, `running_eq`, `residual_eq`, `coins_eq`, `bankQuads_eq`: the greedy and the bank\n" ++
    "  (`Example.Basic`, mirroring `TileFrame.greedy`/`orient`/`bank`/`apOrders_D`);\n" ++
    "* `final_eq`: the blocks on the columns in their chosen orders and signs;\n" ++
    "* `tiles_rules`: the placed tiles are `exTiles` applied to the construction's own objects;\n" ++
    "* `tiling : Tiling n` (`LN/TileFrame.lean`), `lhs_eq`, `rhs_eq`: its two sides are `lhsD`, `rhsD`;\n" ++
    "* `solution : Solution n` of the original specification with these sides (`valid`, `eqProd` by\n" ++
    "  `decide`), and `toSolution_lhs/rhs`: the frame theorem's own solution has the same sides;\n" ++
    "* `example_main`: the whole chain in one statement.\n-/\n\n"
  s := s ++ "set_option maxRecDepth 100000\n\n"
  s := s ++ s!"namespace PowerProducts.Example.{modName}\n\n" ++
    "open PowerProducts PowerProducts.TileFrame PowerProducts.Slide PowerProducts.Example\n\n"
  -- columns
  s := s ++ "/-! ## The columns -/\n\n"
  s := s ++ s!"theorem sqp_eq : sqp {n} = {sqp n} := by\n" ++
    s!"  have h : Nat.sqrt {n} = {sq} := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm\n" ++
    "  unfold sqp; rw [h]; try decide\n\n"
  s := s ++ s!"/-- `start {n}` with `sqp {n}` evaluated -/\n" ++
    s!"def startD (k : ℕ) : ℕ := if k = 1 ∨ ({n} % 4 = 1 ∧ k = {sqp n}) then 1 else 0\n\n" ++
    s!"theorem start_eq : start {n} = startD := by funext k; unfold start startD; rw [sqp_eq]\n\n" ++
    s!"/-- `use {n}` with `sqp {n}` evaluated -/\n" ++
    s!"def useD (k : ℕ) : ℕ := height (2 * {n}) k - startD k - (if k = 1 ∧ {n} % 8 = 6 then 1 else 0)\n\n" ++
    s!"theorem use_eq : use {n} = useD := by funext k; unfold use useD; rw [start_eq]\n\n"
  s := s ++ s!"/-- the columns `(k, start level, usable height)` -/\ndef colsD : List (ℕ × ℕ × ℕ) := {colsD}\n\n" ++
    s!"theorem columns_eq : (oddCols (2 * {n})).map (fun k => (k, start {n} k, use {n} k)) = colsD := by\n" ++
    "  rw [start_eq, use_eq]; decide\n\n"
  s := s ++ s!"/-- the exponents: odd numbers in `(N/4, N]` and numbers `≡ 2 (mod 4)` in `(N/2, N]` -/\n" ++
    s!"def expsD : List ℕ := {frameExps N2}\n\n" ++
    s!"theorem exps_eq : frameExps (2 * {n}) = expsD := by decide\n\n"
  -- params
  s := s ++ "/-! ## The parameters and the layout -/\n\n"
  s := s ++ s!"def PN : Params := ⟨{P.n}, {P.σ}, {P.τ}, {P.m}, {P.F}, {P.H}, {P.p}, {P.tl}⟩\n\n" ++
    s!"theorem params_eq : params {n} = PN := by\n" ++
    "  unfold params; rw [use_eq, sqp_eq]; simp only [PN, Params.mk.injEq]; decide\n\n"
  let nm := I.nums
  s := s ++ s!"/-- layout numbers (name, value) -/\ndef layoutNums : List (String × ℕ) := {reprStr (nm.map fun x => (x.1, x.2.2))}\n\n" ++
    s!"theorem layout_nums : [{", ".intercalate (nm.map fun x => x.2.1)}] = layoutNums.map (·.2) := by\n" ++
    "  decide\n\n"
  let ll := I.lists
  s := s ++ s!"/-- layout lists (name, value) -/\ndef layoutLists : List (String × List ℕ) := {reprStr (ll.map fun x => (x.1, x.2.2))}\n\n" ++
    s!"theorem layout_lists : [{", ".intercalate (ll.map fun x => x.2.1)}] = layoutLists.map (·.2) := by\n" ++
    "  decide\n\n"
  let rr := I.runs
  s := s ++ s!"/-- free runs `(start, number of dominoes)` (name, value) -/\n" ++
    s!"def layoutRuns : List (String × List (ℕ × ℕ)) := {reprStr (rr.map fun x => (x.1, x.2.2))}\n\n" ++
    s!"theorem layout_runs : [{", ".intercalate (rr.map fun x => x.2.1)}] = layoutRuns.map (·.2) := by\n" ++
    "  decide\n\n"
  -- inventory
  s := s ++ "/-! ## The inventory -/\n\n"
  let invs : List (String × String × String) :=
    [("T3", I.ex "T3", showBs I.T3), ("T5", I.ex "T5", showBs I.T5), ("T6", I.ex "T6", showBs I.T6),
     ("Q", I.ex "Q", showBs I.Q), ("Qrest", I.ex "Qrest", showBs I.Qrest),
     ("Fl", I.ex "Fl", showBs I.Fl), ("Qa", I.ex "Qa", showBs I.Qa)]
  let pexpr := fun (e : String) => "(" ++ e.replace "PN" s!"(params {n})" ++ ")"
  for (nmI, e, v) in invs do
    s := s ++ s!"def {nmI}D : List Block := {v}\n\n" ++
      s!"theorem {nmI}_eq : {pexpr e} = {nmI}D := by rw [params_eq]; decide\n\n"
  s := s ++ s!"def bankD : List ℕ := {I.bank}\n\n" ++
    s!"theorem bank_eq : {pexpr (I.ex "bank")} = bankD := by rw [params_eq]; decide\n\n"
  s := s ++ s!"def piecesD : List Piece := [{", ".intercalate (P.pieces.map showPiece)}]\n\n" ++
    s!"theorem pieces_eq : (params {n}).pieces = piecesD := by rw [params_eq]; rfl\n\n" ++
    "theorem piecesD_valid : ∀ p ∈ piecesD, p.Valid := by\n" ++
    s!"  rw [← pieces_eq]; exact (params {n}).pieces_valid\n\n"
  -- placement
  s := s ++ "/-! ## Placement: head tile by usable height mod 4, then quads (`TileFrame.assign`) -/\n\n"
  s := s ++ s!"def canonD : List (List Block) := [{", ".intercalate (canon.map showBs)}]\n\n" ++
    s!"theorem placement_eq : (oddCols (2 * {n})).map (assign (use {n}) (oddCols (2 * {n})) T3D T5D T6D QD) =\n" ++
    "    canonD := by rw [use_eq]; decide\n\n"
  -- sort
  s := s ++ "/-! ## Balance: greedy order, signs, bank -/\n\n"
  s := s ++ s!"/-- `Fl` sorted by `|D|` decreasing, as indices into `FlD` -/\ndef sortIdx : List ℕ := {idx}\n\n" ++
    "def ZD : List (Block × ℕ) := sortIdx.map fun i => (FlD.getD i [], i)\n\n" ++
    s!"def FsD : List Block := {showBs Fs}\n\n" ++
    s!"theorem Fs_eq : sortByD {pexpr (I.ex "Fl")} = FsD := by\n" ++
    "  rw [Fl_eq, sortByD_eq_of_zipIdx FlD ZD (by decide) (by decide)]; decide\n\n"
  if signVariant then
    s := s ++ s!"/-- the greedy's signs (exact rule) -/\ndef greedySignsD : List ℤ := {signs Fs}\n\n" ++
      "theorem signs_eq : signs FsD = greedySignsD := by decide\n\n" ++
      s!"/-- what the exact rule leaves to the bank -/\ntheorem residual_eq : residual FsD = {residual Fs} := by decide\n\n" ++
      s!"theorem bank_length : bankD.length = {I.bank.length} := by decide\n\n" ++
      "/-- **VARIANT**: signs found by exhaustive search (not the greedy), such that the bank pays the\n" ++
      "rest exactly -/\n" ++
      s!"def signsD : List ℤ := {sgV}\n\ndef coinsD : List ℤ := {csV}\n\n" ++
      s!"theorem variant_residual : -((List.zipWith orientB signsD FsD).map (wsum 0)).sum = {resV} := by decide\n\n" ++
      "def tblD : List (Block × Block) := chosenWith signsD coinsD FsD QaD bankD\n\n"
  else
    s := s ++ s!"def signsD : List ℤ := {signs Fs}\n\ntheorem signs_eq : signs FsD = signsD := by decide\n\n" ++
    s!"def runningD : List ℤ := {running Fs}\n\ntheorem running_eq : running FsD = runningD := by decide\n\n" ++
    s!"theorem residual_eq : residual FsD = {residual Fs} := by decide\n\n" ++
    s!"def coinsD : List ℤ := {coins Fs I.bank}\n\ntheorem coins_eq : coins FsD bankD = coinsD := by decide\n\n" ++
    s!"def bankQuadsD : List Block := {showBs (bankQuads Fs I.bank)}\n\n" ++
    "theorem bankQuads_eq : bankQuads FsD bankD = bankQuadsD := by decide\n\n" ++
    s!"/-- canonical → chosen block -/\n" ++
    "def tblD : List (Block × Block) := chosen FsD QaD bankD\n\n"
  s := s ++ s!"def finalD : List (List Block) := [{", ".intercalate (final.map showBs)}]\n\n" ++
    s!"theorem final_eq : (oddCols (2 * {n})).map (finalBlocks {n} (use {n}) T3D T5D T6D QD tblD) = finalD := by\n" ++
    "  rw [use_eq]; decide\n\n"
  -- tiling
  let chExpr := if signVariant then "chosenWith signsD coinsD" else "chosen"
  s := s ++ "/-! ## The tiling and the solution -/\n\n"
  s := s ++ s!"def tilesD : List Tile := exTiles {n} startD useD T3D T5D T6D QD tblD\n\n" ++
    s!"theorem tiles_rules : exTiles {n} (start {n}) (use {n}) {pexpr (I.ex "T3")} {pexpr (I.ex "T5")}\n" ++
    s!"    {pexpr (I.ex "T6")} {pexpr (I.ex "Q")}\n" ++
    s!"    ({chExpr} (sortByD {pexpr (I.ex "Fl")}) {pexpr (I.ex "Qa")} {pexpr (I.ex "bank")}) = tilesD := by\n" ++
    "  rw [start_eq, use_eq, T3_eq, T5_eq, T6_eq, Q_eq, Fs_eq, Qa_eq, bank_eq]; rfl\n\n"
  s := s ++ s!"theorem perm_ok : permB {n} tilesD piecesD = true := by decide\n\n" ++
    "theorem zero_ok : zeroB tilesD = true := by decide\n\n" ++
    "theorem bal_ok : balB tilesD piecesD = true := by decide\n\n" ++
    s!"/-- **the tiling** of `1..{N2}` (`LN/TileFrame.lean`) -/\n" ++
    s!"def tiling : Tiling {n} := mkTiling {n} tilesD piecesD perm_ok zero_ok piecesD_valid bal_ok\n\n"
  s := s ++ s!"def lhsD : List (ℕ × ℕ) := {lhs}\n\n" ++ s!"def rhsD : List (ℕ × ℕ) := {rhs}\n\n" ++
    "theorem lhs_eq : tiling.lhs = lhsD := by decide\n\n" ++
    "theorem rhs_eq : tiling.rhs = rhsD := by decide\n\n"
  s := s ++ s!"/-- **the displayed solution**, checked against the original specification -/\n" ++
    s!"def solution : Solution {n} where\n  lhs := lhsD\n  rhs := rhsD\n  valid := by decide\n  eqProd := by decide\n\n" ++
    "theorem toSolution_lhs : tiling.toSolution.lhs = lhsD := lhs_eq\n\n" ++
    "theorem toSolution_rhs : tiling.toSolution.rhs = rhsD := rhs_eq\n\n"
  s := s ++ s!"/-- **The chain in one statement**: the construction's own objects at n = {n}\n" ++
    "(`params`, `start`, `use`, inventory, `sortByD`, greedy + bank of `Example.Basic`, `assign`)\n" ++
    "give a tiling whose two sides are `lhsD` and `rhsD`; these use every number of `1..2n` once\n" ++
    "and have equal products. -/\n" ++
    s!"theorem example_main : ∃ T : Tiling {n},\n" ++
    s!"    T.tiles = exTiles {n} (start {n}) (use {n}) {pexpr (I.ex "T3")} {pexpr (I.ex "T5")}\n" ++
    s!"      {pexpr (I.ex "T6")} {pexpr (I.ex "Q")}\n" ++
    s!"      ({chExpr} (sortByD {pexpr (I.ex "Fl")}) {pexpr (I.ex "Qa")} {pexpr (I.ex "bank")}) ∧\n" ++
    s!"    T.pieces = (params {n}).pieces ∧ T.lhs = lhsD ∧ T.rhs = rhsD ∧\n" ++
    s!"    isPermOfRange (flattenPairs (lhsD ++ rhsD)) (2 * {n}) = true ∧ prodPow lhsD = prodPow rhsD :=\n" ++
    "  ⟨tiling, tiles_rules.symm, pieces_eq.symm, lhs_eq, rhs_eq, solution.valid, solution.eqProd⟩\n\n"
  -- the general frame theorem's hypotheses
  let Ds := I.Fl.map fun b => |wsum 0 b|
  let Mx : ℤ := Ds.foldl max 0
  let K : ℤ := I.bank.length
  let smallOK := decide (Mx ≤ 10 * K + (Ds.filter (fun d => decide (d ≤ 10 * K))).sum)
  let small6 := decide (6 * (n : ℤ) ≤ 10 * K + (Ds.filter (fun d => decide (d ≤ 10 * K))).sum)
  let parSum := (I.Fl.map (wsum 0)).sum
  let gOK := smallOK && decide (2 ≤ I.bank.length) && parSum % 2 == 0
  s := s ++ "/-! ## The hypotheses of the general frame theorem at this `n`\n\n" ++
    "`TileFrame.solution_of_inventory_unsorted` is the theorem through which the general proof\n" ++
    "(`Slide.solution_of_specs` / `Free6`) produces its solutions. Its bound `M` is a free parameter\n" ++
    s!"of that theorem; the general proof takes `M = 6n` (= {6 * n} here), for which `hsmall` " ++
    (if small6 then "holds" else "FAILS") ++ s!" at n = {n};\nwith `M = max |D| = {Mx}` " ++
    (if smallOK then "it holds" else "it FAILS") ++ ". The construction (tiles, order, greedy) does not depend on `M`. -/\n\n"
  if gOK then
    let quads := I.bank.foldr (fun _ acc => s!"(.cons ⟨rfl, by decide⟩ {acc})") ".nil"
    s := s ++ s!"/-- the frame theorem's hypotheses hold for the construction's inventory at n = {n}\n" ++
      s!"(with `M = {Mx}`); hence a solution by the general route as well -/\n" ++
      s!"theorem general_route : Nonempty (Solution {n}) :=\n" ++
      s!"  solution_of_inventory_unsorted {n} startD useD T3D T5D T6D QD piecesD (by decide) (by decide)\n" ++
      "    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n" ++
      "    piecesD_valid (by decide) FlD QaD bankD (by decide) (by decide)\n" ++
      s!"    {quads}\n" ++
      s!"    (by decide) {Mx} (by decide) (by decide) ⟨{parSum / 2}, by decide⟩\n\n"
  else
    s := s ++ "-- (the hypotheses of `solution_of_inventory_unsorted` do not all hold at this n; no general-route theorem)\n\n"
  s := s ++ s!"end PowerProducts.Example.{modName}\n"
  if !ok then s := "-- WARNING: the computed tiling does NOT pass the checks; this file will not build\n" ++ s
  return s

/-- the minimality file: for every `3 ≤ n < hi`, the computed tiling of the exact rules fails the
checks of `Tiling n` (`tilingFails`), and, where it does, already the canonical inventory placed by
`assign` does not cover `1..2n` (`coverFails`, independent of signs and orders) -/
def genMinimal (ver : String) (lo hi : ℕ) : String := Id.run do
  let modName := if ver = "free6" then "MinimalFree6" else "MinimalSlide"
  let pf := if ver = "free6" then "Free6/Layout.lean" else "Slide/Layout.lean"
  let mut s := "import Example.Basic\nimport Slide.Layout\n" ++
    (if ver = "free6" then "import Free6.Layout\n" else "") ++ "\n"
  s := s ++ s!"/-!\n# Minimality of the worked example under the exact rules ({ver}, `{pf}`) — agent EX\n\n" ++
    "GENERATED by `research/beautiful/example/Gen.lean minimal " ++ ver ++ s!" {lo} {hi}`. For every n with\n" ++
    s!"`{lo} ≤ n < {hi}`, namespace `N<n>`:\n\n" ++
    "* `tilingFails`: the tiles of the exact rules, placed by `TileFrame.assign`, oriented by the\n" ++
    "  greedy and the bank (`Example.Basic`, the same pipeline as the verified examples), do NOT pass\n" ++
    "  the checks of a `Tiling n` (`permB && zeroB && balB = false`);\n" ++
    "* `coverFails` (where it holds): already the canonical blocks (no re-orientation) do not use\n" ++
    "  every number of `1..2n` exactly once, so no choice of signs or orders can help.\n\n" ++
    "Kernel evaluation only (`decide`/`rfl`).\n-/\n\nset_option maxRecDepth 100000\n\n" ++
    s!"namespace PowerProducts.Example.{modName}\n\n" ++
    "open PowerProducts PowerProducts.TileFrame PowerProducts.Slide PowerProducts.Example\n\n"
  for n in List.range' lo (hi - lo) do
    let P := params n
    let I := if ver = "free6" then free6Inv P else slideInv P
    let pexpr := fun (e : String) => "(" ++ e.replace "PN" s!"(params {n})" ++ ")"
    let Fs := sortByD I.Fl
    let tbl := chosen Fs I.Qa I.bank
    let ts := exTiles n (start n) (use n) I.T3 I.T5 I.T6 I.Q tbl
    let ok := permB n ts P.pieces && zeroB ts && balB ts P.pieces
    let tc := exTiles n (start n) (use n) I.T3 I.T5 I.T6 I.Q []
    let covFail := !(permB n tc P.pieces)
    if ok then
      s := s ++ s!"-- n = {n}: the exact rules PASS (no failure theorem)\n\n"
      continue
    s := s ++ s!"namespace N{n}\n\n" ++
      s!"theorem sqp_eq : sqp {n} = {sqp n} := by\n" ++
      s!"  have h : Nat.sqrt {n} = {Nat.sqrt n} := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm\n" ++
      "  unfold sqp; rw [h]; try decide\n\n" ++
      s!"def startD (k : ℕ) : ℕ := if k = 1 ∨ ({n} % 4 = 1 ∧ k = {sqp n}) then 1 else 0\n\n" ++
      s!"theorem start_eq : start {n} = startD := by funext k; unfold start startD; rw [sqp_eq]\n\n" ++
      s!"def useD (k : ℕ) : ℕ := height (2 * {n}) k - startD k - (if k = 1 ∧ {n} % 8 = 6 then 1 else 0)\n\n" ++
      s!"theorem use_eq : use {n} = useD := by funext k; unfold use useD; rw [start_eq]\n\n" ++
      s!"def PN : Params := ⟨{P.n}, {P.σ}, {P.τ}, {P.m}, {P.F}, {P.H}, {P.p}, {P.tl}⟩\n\n" ++
      s!"theorem params_eq : params {n} = PN := by\n" ++
      "  unfold params; rw [use_eq, sqp_eq]; simp only [PN, Params.mk.injEq]; decide\n\n" ++
      s!"def sortIdx : List ℕ := {zipIdxSorted I.Fl}\n\n" ++
      s!"theorem Fs_eq : sortByD ({I.ex "Fl"}) = (sortIdx.map fun i => (({I.ex "Fl"}).getD i [], i)).map (·.1) :=\n" ++
      s!"  sortByD_eq_of_zipIdx _ _ (by decide) (by decide)\n\n" ++
      s!"theorem tilingFails : (permB {n} (exTiles {n} (start {n}) (use {n}) {pexpr (I.ex "T3")} {pexpr (I.ex "T5")}\n" ++
      s!"    {pexpr (I.ex "T6")} {pexpr (I.ex "Q")} (chosen (sortByD {pexpr (I.ex "Fl")}) {pexpr (I.ex "Qa")}\n" ++
      s!"      {pexpr (I.ex "bank")})) (params {n}).pieces &&\n" ++
      s!"    zeroB (exTiles {n} (start {n}) (use {n}) {pexpr (I.ex "T3")} {pexpr (I.ex "T5")}\n" ++
      s!"    {pexpr (I.ex "T6")} {pexpr (I.ex "Q")} (chosen (sortByD {pexpr (I.ex "Fl")}) {pexpr (I.ex "Qa")}\n" ++
      s!"      {pexpr (I.ex "bank")}))  &&\n" ++
      s!"    balB (exTiles {n} (start {n}) (use {n}) {pexpr (I.ex "T3")} {pexpr (I.ex "T5")}\n" ++
      s!"    {pexpr (I.ex "T6")} {pexpr (I.ex "Q")} (chosen (sortByD {pexpr (I.ex "Fl")}) {pexpr (I.ex "Qa")}\n" ++
      s!"      {pexpr (I.ex "bank")})) (params {n}).pieces) = false := by\n" ++
      "  rw [start_eq, use_eq, params_eq, Fs_eq]; decide\n\n"
    if covFail then
      s := s ++ s!"theorem coverFails : permB {n} (exTiles {n} (start {n}) (use {n}) {pexpr (I.ex "T3")} {pexpr (I.ex "T5")}\n" ++
        s!"    {pexpr (I.ex "T6")} {pexpr (I.ex "Q")} []) (params {n}).pieces = false := by\n" ++
        "  rw [start_eq, use_eq, params_eq]; decide\n\n"
    else
      s := s ++ s!"-- n = {n}: the canonical inventory DOES cover 1..2n; the failure is the balance\n" ++
        s!"theorem residual_eq : residual (sortByD {pexpr (I.ex "Fl")}) = {residual Fs} := by\n" ++
        "  rw [params_eq, Fs_eq]; decide\n\n" ++
        s!"theorem bank_length : {pexpr (I.ex "bank")}.length = {I.bank.length} := by rw [params_eq]; decide\n\n"
    s := s ++ s!"end N{n}\n\n"
  s := s ++ s!"end PowerProducts.Example.{modName}\n"
  return s

end EXGen

def main (args : List String) : IO Unit := do
  if args.getD 0 "" == "minimal" then
    let ver := args.getD 1 "slide"
    IO.FS.writeFile (args.getD 4 "/dev/stdout")
      (EXGen.genMinimal ver (args.getD 2 "3").toNat! (args.getD 3 "39").toNat!)
    return
  let ver := args.getD 0 "slide"
  let n := (args.getD 1 "39").toNat!
  let out := args.getD 2 "/dev/stdout"
  IO.FS.writeFile out (EXGen.gen ver n (args.getD 3 "" == "signs"))
