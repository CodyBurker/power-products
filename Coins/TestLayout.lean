import Coins.Layout
import FC.Greedy

/-!
# Coins — test harness for the layout (agent LF) — a discovery tool, NOT a proof

* `check n : List String` evaluates every hypothesis of the frame theorem
  (`FC.solution_of_crumbs_unsorted`: greedy hypothesis in the order-free form `hM` + `hsmall`; and
  also `hg` of `FC.solution_of_crumbs` on the sorted list) on the inventory of `Coins/Layout.lean`,
  and the position inequalities `pos` (I1–I3, the square window, `T ≥ 1`); it returns the names of
  those that fail (`[]` = all hold). Permutations are tested by sorting.
* `dump n` prints the inventory (crumbs, signed blocks, bank) in the format of
  `scripts/fc_verify.py`, which packs the columns, balances (greedy with the crumbs' torque as an
  offset, then the bank) and **checks the resulting solution exactly** against the original
  statement. That is the end-to-end validation of the layout.

Command line: `lake env lean --run Coins/TestLayout.lean (check | dump | info) lo cnt [step]`,
at most 128 values of `n` per process. Nothing in this file is used by any theorem.
-/

namespace PowerProducts.Coins

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

def sortNat (l : List ℕ) : List ℕ := (l.toArray.qsort (· < ·)).toList

def absD (b : Block) : ℤ := |wsum 0 b|

/-- left side of `hexps` -/
def expsLhs (P : Params) : List ℕ :=
  (P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap (List.map Prod.fst) ++ P.cr ++
    (if FC.dn P.n = 1 then [P.p ^ 2, P.σ, 2 * P.σ] else [])

/-- right side of `hexps` -/
def expsRhs (n : ℕ) : List ℕ :=
  (if FC.up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n)

/-- `hg` for a list sorted by decreasing `|D|`: every item is at most `B` plus the later ones -/
def greedyOK (B : ℤ) : List ℤ → Bool × ℤ
  | [] => (true, 0)
  | d :: l => let (ok, s) := greedyOK B l; (ok && decide (d ≤ B + s), s + d)

/-- the position inequalities: I3, I1, I2 (with the square window), `T ≥ 1` -/
def pos (P : Params) : Bool :=
  decide (8 * P.H ≤ P.Δ) && decide (P.om + 4 * P.F ≤ 2 * P.τ + 4) &&
    decide (P.de + 2 * P.F ≤ P.top) && decide (P.top ≤ P.N + 1) && decide (1 ≤ P.T) &&
    decide (8 * P.H + 4 ≤ P.de)

/-- the hypotheses of the frame theorem for the layout, each as a `Bool` -/
def checks (n : ℕ) : List (String × Bool) :=
  let P := params n
  let ks := cols3 (2 * n)
  let u := use3 n P.p
  let r := P.cr.length
  let K : ℤ := P.bank.length
  let Ds := P.Fl.map absD
  [ ("pos", pos P),
    ("room", decide (r + FC.up n + 3 ≤ height (2 * n) 1) &&
      (FC.dn n != 1 || (P.p % 2 == 1 && decide (3 ≤ P.p) && decide (8 * P.p ≤ 2 * n)))),
    ("r10", decide (r ≤ 10)),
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
    ("hg", (greedyOK (10 * K) ((sortByD P.Fl).map absD)).1),
    ("hM", Ds.all fun d => decide (d ≤ P.M)),
    ("hsmall", decide (P.M ≤ 10 * K + (Ds.filter (fun d => decide (d ≤ 10 * K))).sum)),
    ("hE", decide ((torque P.cr : ℤ) ≤ 10 * K + Ds.sum)),
    ("hpar", ((P.Fl.map (wsum 0)).sum + (torque P.cr : ℤ)) % 2 == 0) ]

/-- names of the failing hypotheses (`[]` = all hold) -/
def check (n : ℕ) : List String := ((checks n).filter fun x => !x.2).map Prod.fst

/-- the parameters of one `n` -/
def info (n : ℕ) : String :=
  let P := params n
  let Ds := P.Fl.map absD
  s!"n={n} d={(FC.up n : ℤ) - FC.dn n} σ={P.σ} τ={P.τ} p={P.p} T={P.T} F={P.F} H={P.H} Δ={P.Δ} " ++
  s!"a0={P.a0} E={P.E} om={P.om} de={P.de} top={P.top} Os={P.Os} Vs={P.Vs} " ++
  s!"K={P.bank.length} dquads={P.dquads.length} cr={P.cr} torque={torque P.cr} " ++
  s!"switch={P.switch} maxD={Ds.foldl max 0} sumD={Ds.sum} " ++
  s!"slackI1={(2 * P.τ + 4 : ℤ) - (P.om + 4 * P.F)} slackI2={(P.top : ℤ) - (P.de + 2 * P.F)} " ++
  s!"slackI3={(P.Δ : ℤ) - 8 * P.H}"

def blockLine (b : Block) : String :=
  "B" ++ String.join (b.map fun (e, s) => s!" {e} {if s then 1 else 0}")

/-- the inventory in the format of `scripts/fc_verify.py` (sixth header field: the exponent of
the square) -/
def dump (n : ℕ) : List String :=
  let P := params n
  [s!"N {n} {P.p} {FC.dn n} {FC.up n} {P.σ}", "C" ++ String.join (P.cr.map fun e => s!" {e}")] ++
    P.Fl.map blockLine ++ (P.bank.map fun x => s!"K {x}") ++ ["E"]

end PowerProducts.Coins

def main (args : List String) : IO Unit := do
  let r := args.drop 1
  let lo := (r.getD 0 "4096").toNat!
  let cnt := (r.getD 1 "1").toNat!
  let step := (r.getD 2 "1").toNat!
  match args.head? with
  | some "info" =>
      for i in List.range cnt do
        IO.println (PowerProducts.Coins.info (lo + step * i))
  | some "dump" =>
      for i in List.range cnt do
        for l in PowerProducts.Coins.dump (lo + step * i) do
          IO.println l
  | some "check" =>
      let mut bad := 0
      for i in List.range cnt do
        let c := PowerProducts.Coins.check (lo + step * i)
        if !c.isEmpty then
          bad := bad + 1
          IO.println s!"FAIL n = {lo + step * i}: {c}"
      IO.println s!"check: n = {lo} + {step}·i, i < {cnt}: {bad} failures"
  | _ => IO.println "usage: (check | dump | info) lo cnt [step]"
