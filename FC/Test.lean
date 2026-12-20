import FC.Crumbs
import FC.Shed

/-!
# FC — test harness for the generic half (agent LF). Not a proof.

`lake env lean --run FC/Test.lean DATA` reads lines written by `scripts/fc_crosscheck.py` from
Agent C's builder (`build_fc.py`, exact check passed) and evaluates, for each `n`, the hypotheses
of `FC.solution_of_crumbs` that do not concern the scale:

* `room`  — `Room n r p`;
* `c3`, `c5`, `c6` — the inventory meets the demand of the columns `m ≥ 3` (`cols3`);
* `len`   — the blocks have `3·#T3 + 5·#T5 + 6·#T6 + 4·#Q` exponents;
* `hexps` — blocks' exponents ++ crumbs ++ (`p², n, 2n` if `d = −1`) is a permutation of
            (`2^t` if `d = +1`) ++ `frameExps (2n)` (by sorting);
* `col1`  — `use 1 ≡ 0 (mod 4)` and `≥ 3` (the conclusion of `use_one_mod4`);
* `tops`  — the tops of the odd free runs (`FC.tops`) are among the builder's crumbs;
* `count` — `|FC.crumbsOf Os Vs f| + [d = +1]` is the builder's number of crumbs;
* `torque` — `torque cr ≤ 45·2n`.

(The builder sheds the *top* O-domino and re-cuts from the top; `FC.crumbsOf` takes the lists in
the order given, so only the number of level-2 crumbs is compared, not their values.)
-/

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

def parseNats (s : String) : List Nat := (s.splitOn " ").filterMap String.toNat?

def toPairs : List Nat → List (Nat × Nat)
  | a :: b :: r => (a, b) :: toPairs r
  | _ => []

def sortN (l : List Nat) : List Nat := (l.toArray.qsort (· < ·)).toList

/-- the names of the failed checks, and a summary -/
def checkLine (line : String) : Option (Nat × List String × String) :=
  match line.splitOn "|" with
  | [h, os, vs, crs, cs, es] =>
    match parseNats h, parseNats cs with
    | [n, p, f], [n3, n5, n6, n4] =>
      let Os := toPairs (parseNats os)
      let Vs := toPairs (parseNats vs)
      let cr := parseNats crs
      let E := parseNats es
      let r := cr.length
      let u := use n r p
      let u3 := use3 n p
      let ks := cols3 (2 * n)
      let checks : List (String × Bool) := [
        ("room", decide (r + up n + 3 ≤ height (2 * n) 1) &&
          (dn n != 1 || (p % 2 == 1 && decide (3 ≤ p) && decide (8 * p ≤ 2 * n)))),
        ("c3", n3 == classCount u3 ks 3),
        ("c5", n5 == classCount u3 ks 1),
        ("c6", n6 == classCount u3 ks 2),
        ("len", E.length == 3 * n3 + 5 * n5 + 6 * n6 + 4 * n4),
        ("hexps", sortN (E ++ cr ++ (if dn n = 1 then [p ^ 2, n, 2 * n] else [])) ==
          sortN ((if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n))),
        ("col1", u 1 % 4 == 0 && decide (3 ≤ u 1)),
        ("tops", (tops Os Vs).all cr.contains),
        ("count", (crumbsOf Os Vs f).length + up n == r),
        ("torque", decide (torque cr ≤ 45 * (2 * n)))]
      some (n, (checks.filter (fun c => !c.2)).map Prod.fst,
        s!"d={(up n : Int) - dn n} r={r} p={p} use1={u 1} torque={torque cr} " ++
        s!"T3={n3} T5={n5} T6={n6} Q={n4}")
    | _, _ => none
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let lines := (← IO.FS.lines path).toList.filter (· ≠ "")
    let mut bad := 0
    for line in lines do
      match checkLine line with
      | some (n, fails, info) =>
        if fails.isEmpty then IO.println s!"n={n} ok {info}"
        else
          bad := bad + 1
          IO.println s!"n={n} FAILED {fails} {info}"
      | none =>
        bad := bad + 1
        IO.println "unreadable line"
    IO.println s!"{lines.length} lines, {bad} failures"
    return (if bad == 0 then 0 else 1)
  | _ =>
    IO.println "usage: Test DATA"
    return 2
