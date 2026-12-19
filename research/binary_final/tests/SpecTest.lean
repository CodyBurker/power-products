import BinaryDesign.Spec
open PowerProducts PowerProducts.BinaryObligations PowerProducts.DesignL

def isExpB (n x : ℕ) : Bool :=
  decide (1 ≤ x) && decide (x ≤ 2 * n) &&
    ((x % 2 == 1 && decide (n < 2 * x)) || (x % 4 == 2 && decide (n < x)) || (n % 4 == 2 && x == 1)) &&
    !(n % 4 == 1 && x == pD n * pD n)
def inRunB (r : ℕ × ℕ × ℕ) (x : ℕ) : Bool := decide (r.1 ≤ x) && decide (x ≤ r.2.1) && (x - r.1) % r.2.2 == 0
def countB (n : ℕ) : Bool := decide (qNeed n ≤ (allq n).length) &&
  start1 n + (junkRaw n).length + 4 * ((allq n).length - qNeed n) == colLen n 1
def intervalsB (n : ℕ) : Bool :=
  let A := gExps (atoms n false); let C := gExps (coins n)
  (List.range (2 * n + 1)).all fun x => !isExpB n x ||
    (A.contains x || C.contains x || (runs n).any (fun r => inRunB r x) || x == hole n ||
      (n % 4 == 2 && x == 1) || (n % 4 == 1 && (x == eD n || x == 2 * eD n)))
def runCutB (n : ℕ) : Bool :=
  let Q := gExps (quads n); let L := gExps (looses n); let J := junkRaw n
  (runs n).all fun r => (List.range (2 * n + 1)).all fun x => !inRunB r x ||
    (Q.contains x || L.contains x || J.contains x)
def runsOK (n : ℕ) : Bool := (runs n).all fun r => decide (r.1 ≤ r.2.1)
#eval [4096, 4097, 4098, 4099, 4500, 5001, 6002, 7003].map fun n => (n, countB n, intervalsB n, runCutB n, runsOK n)
