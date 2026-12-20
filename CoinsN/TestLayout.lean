import CoinsN.Layout

/-!
# CoinsN — test harness for the layout with the balance by rule (agent LF)
# a discovery tool, NOT a proof

* `check n : List String` evaluates the hypotheses of the conditional theorem
  `CoinsN.solution_of_rule` (`CoinsN/Main.lean`) for `params n` — `tray`, `hexps`, `hsw`,
  `hnotes`, `hcoins` — and, as a test of what that theorem derives from them, the sizes and
  counts of the canonical blocks (`l3 … c6`), `rel` (every block of `LR` is a version of its
  canonical block: same exponents, signed sum 0), `even` (`R1` is even) and `bal` (the torques
  of `LR` and the crumbs cancel). It returns the names of those that fail.
* `dump n` prints the solution's parts with their sides (crumbs, blocks of `LR`) in the format
  of `scripts/rule_verify.py`, which only packs the columns as the frame does and **checks the
  result exactly** against the original statement. It does not balance anything.
* `info n`: the data of the rule (`R0`, switch, notes, change, crumbs, domino quads), in the
  notation of `coins_fc.py`, for a comparison with K's builder.

Command line: `lake env lean --run CoinsN/TestLayout.lean (check | dump | info) lo cnt [step]`.
Nothing in this file is used by any theorem.
-/

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame PowerProducts.FC PowerProducts.Coins

def sortNat (l : List ℕ) : List ℕ := (l.toArray.qsort (· < ·)).toList

/-- the canonical blocks -/
def canon (P : Params) : List Block := P.triples ++ P.T5 ++ P.T6 ++ Qc P

def expsLhs (P : Params) : List ℕ :=
  (canon P).flatMap (List.map Prod.fst) ++ cr P ++
    (if FC.dn P.n = 1 then [P.p ^ 2, P.σ, 2 * P.σ] else [])

def expsRhs (n : ℕ) : List ℕ :=
  (if FC.up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n)

def relB (b b' : Block) : Bool :=
  b'.length == b.length && sortNat (b'.map Prod.fst) == sortNat (b.map Prod.fst) && ssum b' == 0

def checks (n : ℕ) : List (String × Bool) :=
  let P := params n
  let ks := cols3 (2 * n)
  let u := use3 n P.p
  let L := LR P
  let cn := canon P
  let r1 := R1 P
  [ ("tray", decide (Tray n (cr P).length P.p)),
    ("hexps", sortNat (expsLhs P) == sortNat (expsRhs n)),
    ("hsw", !(sw P) || decide (1 ≤ P.T)),
    ("hnotes", decide (NotesFit P.Δ (m P) r1)),
    ("hcoins", decide ((pay (afterNotes P.Δ r1)).length ≤ (bank P).length)),
    ("l3", P.triples.all fun b => b.length == 3),
    ("l5", P.T5.all fun b => b.length == 5),
    ("l6", P.T6.all fun b => b.length == 6),
    ("l4", (Qc P).all fun b => b.length == 4),
    ("c3", P.triples.length == classCount u ks 3),
    ("c5", P.T5.length == classCount u ks 1),
    ("c6", P.T6.length == classCount u ks 2),
    ("rel", cn.length == L.length && (cn.zip L).all fun x => relB x.1 x.2),
    ("even", r1 % 2 == 0),
    ("bal", (L.map (wsum 0)).sum + storque (cr P) == 0) ]

def check (n : ℕ) : List String := ((checks n).filter fun x => !x.2).map Prod.fst

/-- the data of the rule: `n R0 switched notes change crumbs dquads` -/
def info (n : ℕ) : String :=
  let P := params n
  let r1 := R1 P
  s!"{n} {R0 P} {if sw P then 1 else 0} {notesK P.Δ r1} {(pay (afterNotes P.Δ r1)).length} " ++
  s!"{(cr P).length} {(dqs P).length}"

def blockLine (b : Block) : String :=
  "B" ++ String.join (b.map fun (e, s) => s!" {e} {if s then 1 else 0}")

/-- the parts of the solution with their sides, for `scripts/rule_verify.py` -/
def dump (n : ℕ) : List String :=
  let P := params n
  [s!"N {n} {P.p} {FC.dn n} {FC.up n} {P.σ}", "C" ++ String.join ((cr P).map fun e => s!" {e}")] ++
    (LR P).map blockLine ++ ["E"]

end PowerProducts.CoinsN

def main (args : List String) : IO Unit := do
  let r := args.drop 1
  let lo := (r.getD 0 "4096").toNat!
  let cnt := (r.getD 1 "1").toNat!
  let step := (r.getD 2 "1").toNat!
  match args.head? with
  | some "info" =>
      for i in List.range cnt do
        IO.println (PowerProducts.CoinsN.info (lo + step * i))
  | some "dump" =>
      for i in List.range cnt do
        for l in PowerProducts.CoinsN.dump (lo + step * i) do
          IO.println l
  | some "check" =>
      let mut bad := 0
      for i in List.range cnt do
        let c := PowerProducts.CoinsN.check (lo + step * i)
        if !c.isEmpty then
          bad := bad + 1
          IO.println s!"FAIL n = {lo + step * i}: {c}"
      IO.println s!"check: n = {lo} + {step}·i, i < {cnt}: {bad} failures"
  | _ => IO.println "usage: (check | dump | info) lo cnt [step]"
