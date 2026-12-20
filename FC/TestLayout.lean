import FC.Layout

/-!
# FC — test harness for the layout (agent LF) — a discovery tool, NOT a proof

* `check n : List String` evaluates every hypothesis of the frame theorem
  (`FC.solution_of_crumbs`, with the greedy hypothesis in the order-free form `hM` + `hsmall`) on
  the inventory of `FC/Layout.lean` and returns the names of those that fail (`[]` = all hold).
  Permutations are tested by sorting.
* `dump n` prints the inventory of `FC/Layout.lean` (crumbs, signed blocks, bank) in the format of
  `scripts/fc_verify.py`, which packs the columns, balances (greedy with the crumbs' torque as an
  offset, then the bank) and **checks the resulting solution exactly** against the original
  statement. That is the end-to-end validation of the layout.

Command line: `lake env lean --run FC/TestLayout.lean (check | dump | info) lo cnt [step]`,
at most 128 values of `n` per process. Nothing in this file is used by any theorem.
-/

namespace PowerProducts.FC

open PowerProducts PowerProducts.TileFrame

def sortNat (l : List ℕ) : List ℕ := (l.toArray.qsort (· < ·)).toList

def absD (b : Block) : ℤ := |wsum 0 b|

/-- left side of `hexps` -/
def expsLhs (P : Params) : List ℕ :=
  (P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap (List.map Prod.fst) ++ P.cr ++
    (if dn P.n = 1 then [P.p ^ 2, P.n, 2 * P.n] else [])

/-- right side of `hexps` -/
def expsRhs (n : ℕ) : List ℕ :=
  (if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n)

/-- the hypotheses of the frame theorem for the layout, each as a `Bool` -/
def checks (n : ℕ) : List (String × Bool) :=
  let P := params n
  let ks := cols3 (2 * n)
  let u := use3 n P.p
  let r := P.cr.length
  let K : ℤ := P.bank.length
  [ ("room", decide (r + up n + 3 ≤ height (2 * n) 1) &&
      (dn n != 1 || (P.p % 2 == 1 && decide (3 ≤ P.p) && decide (8 * P.p ≤ 2 * n)))),
    ("l3", P.T3.all fun b => b.length == 3),
    ("l5", P.T5.all fun b => b.length == 5),
    ("l6", P.T6.all fun b => b.length == 6),
    ("l4", P.Q.all fun b => b.length == 4),
    ("c3", P.T3.length == classCount u ks 3),
    ("c5", P.T5.length == classCount u ks 1),
    ("c6", P.T6.length == classCount u ks 2),
    ("hexps", sortNat (expsLhs P) == sortNat (expsRhs n)),
    ("hF", P.Fl.all fun b => ssum b == 0),
    ("hK", decide (2 ≤ P.bank.length)),
    ("hM", P.Fl.all fun b => decide (absD b ≤ P.M)),
    ("hsmall", decide (P.M ≤ 10 * K + ((P.Fl.map absD).filter (fun d => decide (d ≤ 10 * K))).sum)),
    ("hE", decide ((torque P.cr : ℤ) ≤ 10 * K + (P.Fl.map absD).sum)),
    ("hpar", ((P.Fl.map (wsum 0)).sum + (torque P.cr : ℤ)) % 2 == 0) ]

/-- names of the failing hypotheses (`[]` = all hold) -/
def check (n : ℕ) : List String := ((checks n).filter fun x => !x.2).map Prod.fst

/-- the parameters of one `n` -/
def info (n : ℕ) : String :=
  let P := params n
  s!"n={n} d={(up n : ℤ) - dn n} σ={P.σ} τ={P.τ} S={P.S} m={P.m} F={P.F} H={P.H} c={P.c} " ++
  s!"a={P.a} p={P.p} bLow={P.bLow} Os={P.Os} Vs={P.Vs} |dom4|={(dom4 P.Vs).length} " ++
  s!"|apO|={(apO P.Os).length} rc={P.rc} K={P.bank.length} cr={P.cr} torque={torque P.cr} " ++
  s!"κ={P.κ}"

def blockLine (b : Block) : String :=
  "B" ++ String.join (b.map fun (e, s) => s!" {e} {if s then 1 else 0}")

/-- the inventory in the format of `scripts/fc_verify.py` -/
def dump (n : ℕ) : List String :=
  let P := params n
  [s!"N {n} {P.p} {dn n} {up n}", "C" ++ String.join (P.cr.map fun e => s!" {e}")] ++
    P.Fl.map blockLine ++ (P.bank.map fun x => s!"K {x}") ++ ["E"]

end PowerProducts.FC

def main (args : List String) : IO Unit := do
  let r := args.drop 1
  let lo := (r.getD 0 "4096").toNat!
  let cnt := (r.getD 1 "1").toNat!
  let step := (r.getD 2 "1").toNat!
  match args.head? with
  | some "info" =>
      for i in List.range cnt do
        IO.println (PowerProducts.FC.info (lo + step * i))
  | some "dump" =>
      for i in List.range cnt do
        for l in PowerProducts.FC.dump (lo + step * i) do
          IO.println l
  | some "check" =>
      let mut bad := 0
      for i in List.range cnt do
        let c := PowerProducts.FC.check (lo + step * i)
        if !c.isEmpty then
          bad := bad + 1
          IO.println s!"FAIL n = {lo + step * i}: {c}"
      IO.println s!"check: n = {lo} + {step}·i, i < {cnt}: {bad} failures"
  | _ => IO.println "usage: (check | dump | info) lo cnt [step]"
