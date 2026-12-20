import ExampleCoins.Pipeline
import Coins.TestLayout

/-! Discovery tool (agent EX), not a proof: for each `n`, does the exact Coins pipeline give a
tiling (`okC`, and which field fails: perm / zero / bal), and which hypotheses of the frame theorem
fail (`Coins.check`, LF's harness). Run: `lake env lean research/beautiful/example/CoinsSearch.lean`. -/

open PowerProducts PowerProducts.ExampleCoins PowerProducts.TileFrame

def fields (n : ℕ) : String :=
  let t := tilesC n
  let ps := piecesC n
  s!"perm={permB n t ps} zero={zeroB t} bal={balB t ps}"

#eval show IO Unit from do
  for n in List.range' 3 498 do
    let ok := okC n
    IO.println s!"{n} ok={ok} {fields n} check={PowerProducts.Coins.check n} d={(FC.up n : ℤ) - FC.dn n} T={(Coins.params n).T} F={(Coins.params n).F} H={(Coins.params n).H} K={(Coins.params n).bank.length} res={residual (offsetC n) (sortByD (Coins.params n).Fl)}"
