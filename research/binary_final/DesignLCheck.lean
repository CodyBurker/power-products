import PowerProducts.Basic
import Mathlib.Tactic

/-!
# Binary design: the obligations interface (research/binary_final)

FROZEN INTERFACE (2026-12-06). Agents proving an obligation copy the `Defs` section verbatim
into their own file (research files cannot import each other) and prove the named `Prop`.
Do not edit the definitions; propose changes in HANDOFF.md.

Picture. `N = 2n`. Column `k` (odd, `3 ≤ k`, `4k ≤ N`) holds the bases `k, 2k, …, k·2^(L_k − 1)`,
`L_k = colLen n k`; column 1 holds `1, 2, …, 2^(L₁−1)` (without `1` when `n ≡ 2 mod 4`). The
exponents are the other numbers, `expList n j`. A `Layout` puts a list of signed groups
(exponent, side) on each column, consecutively; column 1 gets single junk cells. When
`n ≡ 1 (mod 4)` the number `j·j` is an extra base (interface v2, square gadget of L2): it carries
exponent `e` on the left and the base `j` (cell 0 of column `j`) carries `2e` on the right,
`(j²)^e = j^(2e)`, defect 0; the other groups of column `j` start at position 1.

Obligations (see HANDOFF.md for owners/status):
* `O1_baseEnum`  (pure arithmetic, construction-independent): column cells enumerate the bases.
* `O2_exactCover` (generic list lemma): pieces with membership predicates, pairwise disjoint and
  covering, concatenate to a permutation of the target.
* `LayoutOK n L`  (construction-specific, one per construction): fields
  `len` (counting), `ghost` (arithmetic, square gadget), `zero` (identities), `cover` (exact cover of the
  exponents), `bank1`/`bank2`/`bank4`/`lvDistinct`/`bankLv`/`chain`/`maxBound` (absorber
  hypotheses, interface v3: a chain of coin levels), `parity` (absorber hypothesis).
* `Composition` (proved by the interface owner): `O1_baseEnum → ∀ n L, LayoutOK n L → Solution n`.
* `E1Layout` (to be defined) + `∀ n ≥ n0, LayoutOK n (e1Layout n)`: split per field.
-/

namespace PowerProducts.BinaryObligations

open PowerProducts

/-! ## Defs (frozen) -/

/-- Odd part of a natural number (`oddPart 0 = 0`). -/
def oddPart (x : ℕ) : ℕ :=
  if h : x ≠ 0 ∧ x % 2 = 0 then oddPart (x / 2) else x
decreasing_by omega

/-- Base predicate for `n` with extra-base parameter `j` (used only when `n ≡ 1 mod 4`). -/
def isBase (n j x : ℕ) : Bool :=
  (decide (4 * oddPart x ≤ 2 * n) && !(n % 4 == 2 && x == 1)) || (n % 4 == 1 && x == j * j)

/-- the exponents: `1..2n` minus the bases -/
def expList (n j : ℕ) : List ℕ := (List.range' 1 (2 * n)).filter (fun x => !isBase n j x)

/-- odd `k` with `3 ≤ k` and `4k ≤ 2n`, increasing -/
def colKeys (n : ℕ) : List ℕ :=
  (List.range (n / 2 + 1)).filter (fun k => k % 2 == 1 && 3 ≤ k && 4 * k ≤ 2 * n)

/-- number of `i` with `k·2^i ≤ 2n` (for `k ≥ 1`) -/
def colLen (n k : ℕ) : ℕ := Nat.log 2 (2 * n / k) + 1

/-- first used position of column 1: base `1` is an exponent when `n ≡ 2 (mod 4)` -/
def start1 (n : ℕ) : ℕ := if n % 4 = 2 then 1 else 0

/-- a signed group: (exponent, side), `true` = left-hand side -/
abbrev SignedGroup := List (ℕ × Bool)

def lhsSum (g : SignedGroup) : ℕ := ((g.filter (fun t => t.2)).map Prod.fst).sum

def rhsSum (g : SignedGroup) : ℕ := ((g.filter (fun t => !t.2)).map Prod.fst).sum

/-- (Z) for one group -/
def ZeroSum (g : SignedGroup) : Prop := lhsSum g = rhsSum g

/-- 2-adic defect of `g` placed on positions `s, s+1, …`: `Σ_right pos·e − Σ_left pos·e` -/
def defectAt : ℕ → SignedGroup → ℤ
  | _, [] => 0
  | s, (e, b) :: g => (if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ)) + defectAt (s + 1) g

/-- local defect (position 0); for a zero-sum group it does not depend on the start -/
def gDefect (g : SignedGroup) : ℤ := defectAt 0 g

/-- sizes `pos·e` of single junk cells on positions `s, s+1, …` -/
def junkSizes : ℕ → List ℕ → List ℕ
  | _, [] => []
  | s, e :: l => s * e :: junkSizes (s + 1) l

/-- A layout of the binary design for one `n`. -/
structure Layout where
  /-- groups of column `k` (for `k ∈ colKeys n`), in position order -/
  groups : ℕ → List SignedGroup
  /-- exponents of column 1, in position order from `start1 n` -/
  junk : List ℕ
  /-- root of the extra base `j·j` (used only when `n % 4 = 1`) -/
  j : ℕ
  /-- exponent of `j·j`; the base `j` (cell 0 of column `j`) gets `2e` on the other side -/
  e : ℕ

/-- first free position of column `k` (after the square gadget's cell) -/
def colStart (n : ℕ) (L : Layout) (k : ℕ) : ℕ := if n % 4 = 1 ∧ k = L.j then 1 else 0

/-- all exponents used by the layout -/
def layoutExps (n : ℕ) (L : Layout) : List ℕ :=
  (colKeys n).flatMap (fun k => ((L.groups k).flatMap id).map Prod.fst) ++ L.junk ++
    (if n % 4 = 1 then [L.e, 2 * L.e] else [])

/-- the defect sizes of all flippable items: groups, junk cells (the square gadget has defect 0) -/
def layoutSizes (n : ℕ) (L : Layout) : List ℕ :=
  (colKeys n).flatMap (fun k => (L.groups k).map (fun g => (gDefect g).natAbs)) ++
    junkSizes (start1 n) L.junk

/-- Coin levels `(count, value)`: each value exceeds 4 and is at most the running bank `S`
(initially `4m + 4`), which then grows by `count · value`. -/
def LevelChain : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | S, (c, w) :: l => 4 < w ∧ w ≤ S ∧ LevelChain (S + c * w) l

/-- `Σ count · value` over the levels -/
def levelTotal (levels : List (ℕ × ℕ)) : ℕ := (levels.map (fun p => p.1 * p.2)).sum

/-! ## Construction-independent obligations -/

/-- **O1** (pure arithmetic). The cells `k·2^i` (`k ∈ colKeys n`, `i < colLen n k`) and the
powers `2^i` (`i < colLen n 1`) enumerate exactly the `x ∈ [1, 2n]` with `4·oddPart x ≤ 2n`. -/
def O1_baseEnum : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((colKeys n).flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i)) ++
      (List.range (colLen n 1)).map (fun i => 2 ^ i)).Perm
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)))

/-- **O2** (generic list lemma). Pieces `(l, p)`: each `l` is nodup with membership `p`; the
`p` are pairwise disjoint; every target element satisfies some `p`, and every `p`-element is in
the target. Then the concatenation is a permutation of the (nodup) target. -/
def O2_exactCover : Prop :=
  ∀ (pieces : List (List ℕ × (ℕ → Bool))) (target : List ℕ), target.Nodup →
    (∀ q ∈ pieces, q.1.Nodup ∧ ∀ x, x ∈ q.1 ↔ q.2 x = true) →
    pieces.Pairwise (fun a b => ∀ x, ¬ (a.2 x = true ∧ b.2 x = true)) →
    (∀ x, x ∈ target ↔ ∃ q ∈ pieces, q.2 x = true) →
    (pieces.flatMap Prod.fst).Perm target

/-! ## Construction-specific obligations: `LayoutOK n L` -/

structure LayoutOK (n : ℕ) (L : Layout) (m : ℕ) (levels : List (ℕ × ℕ)) : Prop where
  /-- **len** (counting): each column is filled exactly; column 1 too -/
  len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
    start1 n + L.junk.length = colLen n 1
  /-- **ghost** (arithmetic, square gadget): for `n ≡ 1 (mod 4)`, `j ∈ colKeys n` and `j·j` is
  an exponent of the plain design (`2n < 4j²`, `j² ≤ 2n`) -/
  ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ 2 * n < 4 * (L.j * L.j) ∧ L.j * L.j ≤ 2 * n
  /-- **zero** (identities): every group of a column `k ≥ 3` is zero-sum -/
  zero : ∀ k ∈ colKeys n, ∀ g ∈ L.groups k, ZeroSum g
  /-- **cover** (exact cover): the exponents used are exactly `expList n L.j` -/
  cover : (layoutExps n L).Perm (expList n L.j)
  /-- **bank** (absorber): defects 1 and 2, `m` defects 4, and for each level `(c, w)` at least
  `c` defects `w`; level values distinct; the levels form a chain from `4m + 4` -/
  bank1 : 1 ∈ layoutSizes n L
  /-- base coins `1, 2` or `1, 1, 1` (interface v4) -/
  bank2 : 2 ∈ layoutSizes n L ∨ 3 ≤ (layoutSizes n L).count 1
  bank4 : m ≤ (layoutSizes n L).count 4
  lvDistinct : (levels.map Prod.snd).Nodup
  bankLv : ∀ q ∈ levels, q.1 ≤ (layoutSizes n L).count q.2
  chain : LevelChain (4 * m + 4) levels
  /-- **maxBound** (absorber): every defect is at most `4m + 4 + Σ c·w` -/
  maxBound : ∀ d ∈ layoutSizes n L, d ≤ 4 * m + 4 + levelTotal levels
  /-- **parity** (absorber): the total defect is even -/
  parity : Even (layoutSizes n L).sum

/-- **Composition** (interface owner): O1 and a layout meeting the obligations give a solution. -/
def Composition : Prop :=
  O1_baseEnum → ∀ (n : ℕ) (L : Layout) (m : ℕ) (levels : List (ℕ × ℕ)), 2 ≤ n →
    LayoutOK n L m levels →
    Nonempty (Solution n)

/-- the target threshold -/
def n0 : ℕ := 4096

/-- **Final statement** (what the project wants): -/
def BinaryTheorem : Prop := ∀ n : ℕ, n0 ≤ n → Nonempty (Solution n)

/-- How the pieces combine (trivial; recorded for the record). -/
theorem binaryTheorem_of (hc : Composition) (h1 : O1_baseEnum)
    (hL : ∀ n, n0 ≤ n → ∃ (L : Layout) (m : ℕ) (levels : List (ℕ × ℕ)), LayoutOK n L m levels) :
    BinaryTheorem := by
  intro n hn
  obtain ⟨L, m, levels, h⟩ := hL n hn
  exact hc h1 n L m levels (by unfold n0 at hn; omega) h

end PowerProducts.BinaryObligations

/-!
# Design L v4 as Lean definitions (`exp/binary-design` DESIGN.md §2 and `verify.py`, with the v4
coin block 1, 2, 4 and the sixes before it, as sent by the coordinator on 2026-12-07)

Checked as `DesignLCheck.lean = Obligations.lean ++ DesignL.lean` (see `assemble.sh`); this file
uses `SignedGroup`, `ZeroSum`, `gDefect`, `colKeys`, `colLen`, `start1`, `Partition` of the
interface (`Partition` comes from `PartitionPart.lean`, so the `designL` partition is in
`DesignLCheck.lean` only through a local copy of the structure; see `DPartition` below).

Status labels: definitions and the theorems below are LEAN; agreement with `verify.py` on sample
`n` is TESTED (`#eval` at the end); cover / counts / absorber conditions are stated in HANDOFF.md
and are not proven here.

Sign convention: `verify.py` writes a group as `[(x, ±1)]`; here `+1` is `(x, false)` (right-hand
side) and `-1` is `(x, true)` (left-hand side), so `gDefect` equals `verify.py`'s
`Σ v2(cell)·(±x)` for a group placed from position 0 (and, being zero-sum, from any position).
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-! ## 1. Group shapes (generic, affine in their parameters) -/

/-- A-triple `{s, v | s+v}`, defect `v - s` -/
def tri (s v : ℕ) : SignedGroup := [(s, false), (s + v, true), (v, false)]
/-- five `{s, v, x+2 | s+v+2, x}`, defect `v - s - x - 6` -/
def five (x s v : ℕ) : SignedGroup :=
  [(x + 2, false), (x, true), (s, false), (s + v + 2, true), (v, false)]
/-- C-triple `{s, b | v}` with `s + b = v`, placed `(s, v, b)`: defect `2b - v = b - s` -/
def ctr (s v b : ℕ) : SignedGroup := [(s, false), (v, true), (b, false)]
/-- the parity switch: the same C-triple placed `(v, b, s)`: defect `b + 2s` -/
def ctrSw (s v b : ℕ) : SignedGroup := [(v, true), (b, false), (s, false)]
/-- six (Design L v4) `{y+1, y+2, y+6 | y, y+4, y+5}`, placed `(y+2, y, y+4, y+6, y+1, y+5)`,
defect `-(y + 11)` -/
def six (y : ℕ) : SignedGroup :=
  [(y + 2, false), (y, true), (y + 4, true), (y + 6, false), (y + 1, false), (y + 5, true)]
/-- block quad `{x, x+3d | x+d, x+2d}`, defect `4d` -/
def quad (x d : ℕ) : SignedGroup := [(x, false), (x + d, true), (x + 2 * d, true), (x + 3 * d, false)]
/-- two equal dominoes `A < B` of difference `d`: `{A, B+d | A+d, B}`, placed `(A+d, A, B+d, B)`,
defect `A - B + 2d` (loose quads of the runs, and the three coins of Design L v4) -/
def loose (A B d : ℕ) : SignedGroup := [(A + d, true), (A, false), (B + d, false), (B, true)]

section shapes
variable (s v b x y w d A B : ℕ)

theorem tri_zero : ZeroSum (tri s v) := by simp [ZeroSum, lhsSum, rhsSum, tri] <;> omega
theorem five_zero : ZeroSum (five x s v) := by simp [ZeroSum, lhsSum, rhsSum, five] <;> omega
theorem ctr_zero (h : s + b = v) : ZeroSum (ctr s v b) := by
  simp [ZeroSum, lhsSum, rhsSum, ctr] <;> omega
theorem ctrSw_zero (h : s + b = v) : ZeroSum (ctrSw s v b) := by
  simp [ZeroSum, lhsSum, rhsSum, ctrSw] <;> omega
theorem six_zero : ZeroSum (six y) := by simp [ZeroSum, lhsSum, rhsSum, six] <;> omega
theorem quad_zero : ZeroSum (quad x d) := by simp [ZeroSum, lhsSum, rhsSum, quad] <;> omega
theorem loose_zero : ZeroSum (loose A B d) := by simp [ZeroSum, lhsSum, rhsSum, loose] <;> omega

theorem tri_defect : gDefect (tri s v) = (v : ℤ) - s := by
  simp [gDefect, defectAt, tri] <;> push_cast <;> ring
theorem five_defect : gDefect (five x s v) = (v : ℤ) - s - x - 6 := by
  simp [gDefect, defectAt, five] <;> push_cast <;> ring
theorem ctr_defect : gDefect (ctr s v b) = 2 * (b : ℤ) - v := by
  simp [gDefect, defectAt, ctr] <;> push_cast <;> ring
theorem ctrSw_defect : gDefect (ctrSw s v b) = (b : ℤ) + 2 * s := by
  simp [gDefect, defectAt, ctrSw] <;> push_cast <;> ring
theorem six_defect : gDefect (six y) = -((y : ℤ) + 11) := by
  simp [gDefect, defectAt, six] <;> push_cast <;> ring
theorem quad_defect : gDefect (quad x d) = 4 * (d : ℤ) := by
  simp [gDefect, defectAt, quad] <;> push_cast <;> ring
theorem loose_defect : gDefect (loose A B d) = (A : ℤ) - B + 2 * d := by
  simp [gDefect, defectAt, loose] <;> push_cast <;> ring

end shapes

/-! ## 2. Parameters (`N = 2n`) -/

/-- `σ`: least odd `> N/4` -/
def sig (n : ℕ) : ℕ := 2 * n / 4 + 1 + (2 * n / 4) % 2
/-- `τ`: greatest odd `≤ N/2` -/
def tau (n : ℕ) : ℕ := n - 1 + n % 2
/-- the square-gadget root of Design L v4: `s = ⌊√(87N/128)⌋`, `p = s` if odd else `s - 1`.
NB: differs from L2's `Residues.pOf` (`5N/8`); L2's general `ghost_field_of` applies. -/
def pD (n : ℕ) : ℕ :=
  if Nat.sqrt (87 * (2 * n) / 128) % 2 = 1 then Nat.sqrt (87 * (2 * n) / 128)
  else Nat.sqrt (87 * (2 * n) / 128) - 1
/-- `1` iff the square gadget is used (`n ≡ 1 mod 4`) -/
def gad (n : ℕ) : ℕ := if n % 4 = 1 then 1 else 0
/-- effective length of column `k` (column `p` loses cell 0 to the gadget) -/
def leff (n k : ℕ) : ℕ := colLen n k - (if n % 4 = 1 ∧ k = pD n then 1 else 0)
/-- `m` = number of odd effective column lengths -/
def mD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 2 == 1)).length
/-- `F` = number of effective lengths `≡ 1 (mod 4)` -/
def FD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 4 == 1)).length
/-- `H` = number of effective lengths `≡ 2 (mod 4)` -/
def HD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 4 == 2)).length
/-- `c = ⌊N/32⌋` -/
def cD (n : ℕ) : ℕ := 2 * n / 32
/-- `a = m - c` -/
def aD (n : ℕ) : ℕ := mD n - cD n
/-- sixes start `x₀ = 2σ + 4a + 4ε`, `ε = [n ≡ 1 mod 4]` -/
def x0 (n : ℕ) : ℕ := 2 * sig n + 4 * aD n + 4 * gad n
/-- five dominoes start `ξ = τ + 2c + 2` -/
def xi (n : ℕ) : ℕ := tau n + 2 * cD n + 2
/-- coin block start `x₁ = x₀ + 8H` -/
def x1 (n : ℕ) : ℕ := x0 n + 8 * HD n
/-- the hole `h = 3σ + 4a - 2F - 2` (junk) -/
def hole (n : ℕ) : ℕ := 3 * sig n + 4 * aD n - 2 * FD n - 2
/-- gadget exponent `e = σ + 2a` (and `2e = 2σ + 4a`) -/
def eD (n : ℕ) : ℕ := sig n + 2 * aD n

/-! ## 3. The pieces -/

/-- A-run: `s_i = σ + 2i`, `v_i = 2σ + 4(a-1-i)`, for `F ≤ i < a` -/
def triples (n : ℕ) : List SignedGroup :=
  (List.range (aD n - FD n)).map fun t =>
    tri (sig n + 2 * (FD n + t)) (2 * sig n + 4 * (aD n - 1 - (FD n + t)))
/-- fives, `i < F`: `x = ξ + 4i` with `s_i, v_i` of the A-run -/
def fives (n : ℕ) : List SignedGroup :=
  (List.range (FD n)).map fun i =>
    five (xi n + 4 * i) (sig n + 2 * i) (2 * sig n + 4 * (aD n - 1 - i))
/-- C-run data, `j < c`: `b' = τ + 2 + 2j`, `v' = 2τ - 4(c-1-j)`, `s' = v' - b'` -/
def cB (n j : ℕ) : ℕ := tau n + 2 + 2 * j
def cV (n j : ℕ) : ℕ := 2 * tau n - 4 * (cD n - 1 - j)
def cS (n j : ℕ) : ℕ := cV n j - cB n j
def ctrs (n : ℕ) : List SignedGroup :=
  (List.range (cD n)).map fun j => ctr (cS n j) (cV n j) (cB n j)
/-- C-run with the parity switch applied to `j = 0` -/
def ctrsSw (n : ℕ) : List SignedGroup :=
  (List.range (cD n)).map fun j =>
    if j = 0 then ctrSw (cS n j) (cV n j) (cB n j) else ctr (cS n j) (cV n j) (cB n j)
/-- sixes, `j < H`: windows `y = x₀ - 1 + 8j` -/
def sixes (n : ℕ) : List SignedGroup :=
  (List.range (HD n)).map fun j => six (x0 n - 1 + 8 * j)
/-- coins `1, 2, 4` (Design L v4): `V {x₁, x₁+4}` and the odds `x₁-1 .. x₁+17` -/
def coins (n : ℕ) : List SignedGroup :=
  [loose (x1 n) (x1 n + 3) 1, loose (x1 n + 9) (x1 n + 15) 2, loose (x1 n - 1) (x1 n + 7) 6]

/-- the free runs `(lo, hi, d)`: R1, R2, U, W', M'', M' (M' split at the hole `p²` with the
gadget: `p² ≤ 87N/128` lands in M' in Design L v4) -/
def runs (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(sig n + 2 * aD n + 2 * gad n, tau n - 4 * cD n, 2), (tau n - 2 * cD n + 2, tau n, 2),
   (3 * sig n + 4 * aD n, 2 * n - 1, 2), (x1 n + 8, 2 * tau n - 4 * cD n, 4),
   (x1 n + 19, 3 * sig n + 2 * aD n - 4, 2)] ++
  (if n % 4 = 1 then
    [(xi n + 4 * FD n, pD n * pD n - 2, 2), (pD n * pD n + 2, x0 n - 3, 2)]
  else [(xi n + 4 * FD n, x0 n - 3, 2)])

/-- number of elements of a run -/
def runCount (r : ℕ × ℕ × ℕ) : ℕ := (r.2.1 - r.1) / r.2.2 + 1
/-- block quads of a run -/
def runQuads (r : ℕ × ℕ × ℕ) : List SignedGroup :=
  (List.range (runCount r / 4)).map fun t => quad (r.1 + 4 * r.2.2 * t) r.2.2
/-- first element after the quads -/
def runRest (r : ℕ × ℕ × ℕ) : ℕ := r.1 + 4 * r.2.2 * (runCount r / 4)
/-- spare pair start (remainder 2 or 3) -/
def runSpare (r : ℕ × ℕ × ℕ) : List ℕ := if 2 ≤ runCount r % 4 then [runRest r] else []
/-- single junk (remainder 1 or 3) -/
def runJunk (r : ℕ × ℕ × ℕ) : List ℕ :=
  if runCount r % 4 = 1 then [runRest r]
  else if runCount r % 4 = 3 then [runRest r + 2 * r.2.2] else []

/-- pair up spare pairs of step `d` into loose quads; an odd one out becomes two junk cells -/
def pairUp (d : ℕ) : List ℕ → List SignedGroup × List ℕ
  | A :: B :: l => (loose A B d :: (pairUp d l).1, (pairUp d l).2)
  | [A] => ([], [A, A + d])
  | [] => ([], [])

def spares (n d : ℕ) : List ℕ := ((runs n).filter (fun r => r.2.2 == d)).flatMap runSpare
def looses (n : ℕ) : List SignedGroup := (pairUp 2 (spares n 2)).1 ++ (pairUp 4 (spares n 4)).1
def quads (n : ℕ) : List SignedGroup := (runs n).flatMap runQuads
/-- all 4-groups in `verify.py`'s order: coins, loose, block quads -/
def allq (n : ℕ) : List SignedGroup := coins n ++ looses n ++ quads n

/-- the junk (column-1 singletons) of `verify.py`, before the leftover quads -/
def junkRaw (n : ℕ) : List ℕ :=
  (if n % 4 = 2 then [1] else []) ++ [hole n] ++ (runs n).flatMap runJunk ++
    (pairUp 2 (spares n 2)).2 ++ (pairUp 4 (spares n 4)).2

/-- column demand for an effective length `L`: one atom (`5, 6, 3` or none) then 4-groups -/
def demandOf (L : ℕ) : List ℕ :=
  if L % 4 = 1 then 5 :: List.replicate ((L - 5) / 4) 4
  else if L % 4 = 2 then 6 :: List.replicate ((L - 6) / 4) 4
  else if L % 4 = 3 then 3 :: List.replicate ((L - 3) / 4) 4
  else List.replicate (L / 4) 4

/-- number of 4-groups the columns `k ≥ 3` take -/
def qNeed (n : ℕ) : ℕ := ((colKeys n).map fun k => ((demandOf (leff n k)).filter (· == 4)).length).sum

/-- the atoms (one per column with `L ≢ 0 mod 4`) -/
def atoms (n : ℕ) (sw : Bool) : List SignedGroup :=
  fives n ++ sixes n ++ (if sw then ctrsSw n else ctrs n) ++ triples n

/-- Column 1 in the frozen interface holds singletons only: sorted junk, then the cells of the
leftover 4-groups (in `verify.py` these stay zero-sum quads; see HANDOFF.md, "column 1"). -/
def junk1 (n : ℕ) : List ℕ :=
  (junkRaw n).mergeSort (fun a b => decide (a ≤ b)) ++ ((allq n).drop (qNeed n)).flatMap (·.map Prod.fst)

/-- local copy of `Partition` (the structure lives in `PartitionPart.lean`) -/
structure DPartition where
  groups : List SignedGroup
  demand : ℕ → List ℕ
  junk : List ℕ
  j : ℕ
  e : ℕ

def designL0 (n : ℕ) (sw : Bool) : DPartition :=
  ⟨atoms n sw ++ (allq n).take (qNeed n), fun k => demandOf (leff n k), junk1 n, pD n, eD n⟩

def dSizes (n : ℕ) (P : DPartition) : List ℕ :=
  P.groups.map (fun g => (gDefect g).natAbs) ++ junkSizes (start1 n) P.junk

/-- switch iff the unswitched total defect is odd -/
def needSw (n : ℕ) : Bool := (dSizes n (designL0 n false)).sum % 2 == 1

/-- **Design L** as a partition -/
def designL (n : ℕ) : DPartition := designL0 n (needSw n)

/-! ## 4. The `zero` field -/

theorem cS_add (n j : ℕ) (hn : 4096 ≤ n) (hj : j < cD n) : cS n j + cB n j = cV n j := by
  unfold cS cV cB cD tau at *; omega

theorem pairUp_fst (d : ℕ) : ∀ l : List ℕ, ∀ g ∈ (pairUp d l).1, ∃ A B, g = loose A B d
  | A :: B :: l, g, hg => by
      simp only [pairUp, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨A, B, rfl⟩
      · exact pairUp_fst d l g hg
  | [_], g, hg => by simp [pairUp] at hg
  | [], g, hg => by simp [pairUp] at hg

theorem allq_zero (n : ℕ) : ∀ g ∈ allq n, ZeroSum g := by
  intro g hg
  simp only [allq, coins, looses, quads, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.mem_singleton, List.mem_flatMap, runQuads, List.not_mem_nil, or_false]
    at hg
  rcases hg with ((rfl | rfl | rfl) | hg | hg) | ⟨r, -, t, -, rfl⟩
  · exact loose_zero _ _ _
  · exact loose_zero _ _ _
  · exact loose_zero _ _ _
  · obtain ⟨A, B, rfl⟩ := pairUp_fst 2 _ g hg; exact loose_zero _ _ _
  · obtain ⟨A, B, rfl⟩ := pairUp_fst 4 _ g hg; exact loose_zero _ _ _
  · exact quad_zero _ _

theorem atoms_zero (n : ℕ) (hn : 4096 ≤ n) (sw : Bool) : ∀ g ∈ atoms n sw, ZeroSum g := by
  intro g hg
  simp only [atoms, fives, sixes, triples, ctrs, ctrsSw, List.mem_append, List.mem_map,
    List.mem_range] at hg
  rcases hg with ((⟨i, -, rfl⟩ | ⟨j, -, rfl⟩) | hg) | ⟨t, -, rfl⟩
  · exact five_zero _ _ _
  · exact six_zero _
  · cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      exact ctr_zero _ _ _ (cS_add n j hn hj)
    · simp only [↓reduceIte, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      split_ifs
      · exact ctrSw_zero _ _ _ (cS_add n j hn hj)
      · exact ctr_zero _ _ _ (cS_add n j hn hj)
  · exact tri_zero _ _

/-- **zero** (LEAN): every group of Design L is zero-sum. -/
theorem designL_zero (n : ℕ) (hn : 4096 ≤ n) : ∀ g ∈ (designL n).groups, ZeroSum g := by
  intro g hg
  simp only [designL, designL0, List.mem_append] at hg
  rcases hg with hg | hg
  · exact atoms_zero n hn _ g hg
  · exact allq_zero n g (List.mem_of_mem_take hg)

/-! ## 5. Exact defects of the pieces (LEAN) -/

theorem ctrs_defect (n : ℕ) (hn : 4096 ≤ n) : ∀ g ∈ ctrs n, gDefect g = 4 * (cD n : ℤ) := by
  intro g hg
  simp only [ctrs, List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  rw [ctr_defect]
  have := cS_add n j hn hj
  have h2 : cV n j + 4 * cD n = 2 * cB n j := by unfold cV cB cD tau at *; omega
  zify at h2 ⊢; omega

/-- the switched C-triple (`j = 0`): `b' + 2s' = 3τ - 8c + 6`, odd -/
theorem ctrSw0_defect (n : ℕ) (hn : 4096 ≤ n) :
    gDefect (ctrSw (cS n 0) (cV n 0) (cB n 0)) = 3 * (tau n : ℤ) - 8 * cD n + 6 := by
  rw [ctrSw_defect]
  have h1 : cS n 0 + 4 * cD n = tau n + 2 := by unfold cS cV cB cD tau; omega
  have h2 : cB n 0 = tau n + 2 := by unfold cB; omega
  zify at h1 h2; omega

theorem coins_defect (n : ℕ) : (coins n).map (fun g => gDefect g) = [-1, -2, 4] := by
  have h : 1 ≤ x1 n := by unfold x1 x0 sig; omega
  obtain ⟨y, hy⟩ : ∃ y, x1 n = y + 1 := ⟨x1 n - 1, by omega⟩
  simp only [coins, List.map_cons, List.map_nil, loose_defect, hy, Nat.add_sub_cancel]
  push_cast
  simp only [List.cons.injEq, and_true]
  refine ⟨by ring, by ring, by ring⟩

theorem runs_step (n : ℕ) : ∀ r ∈ runs n, r.2.2 = 2 ∨ r.2.2 = 4 := by
  unfold runs; split_ifs <;> simp

theorem quads_defect (n : ℕ) : ∀ g ∈ quads n, (gDefect g).natAbs = 8 ∨ (gDefect g).natAbs = 16 := by
  intro g hg
  simp only [quads, List.mem_flatMap, runQuads, List.mem_map, List.mem_range] at hg
  obtain ⟨r, hr, t, -, rfl⟩ := hg
  rw [quad_defect]
  rcases runs_step n r hr with h | h <;> rw [h] <;> simp

theorem fives_defect (n : ℕ) : ∀ i < FD n,
    gDefect (five (xi n + 4 * i) (sig n + 2 * i) (2 * sig n + 4 * (aD n - 1 - i))) =
      ((2 * sig n + 4 * (aD n - 1 - i) : ℕ) : ℤ) - (sig n + 2 * i : ℕ) - (xi n + 4 * i : ℕ) - 6 :=
  fun _ _ => five_defect _ _ _

theorem triples_defect (n : ℕ) : ∀ i, gDefect (tri (sig n + 2 * i) (2 * sig n + 4 * (aD n - 1 - i))) =
      ((2 * sig n + 4 * (aD n - 1 - i) : ℕ) : ℤ) - (sig n + 2 * i : ℕ) :=
  fun _ => tri_defect _ _

theorem sixes_defect (n : ℕ) : ∀ j, gDefect (six (x0 n - 1 + 8 * j)) =
    -(((x0 n - 1 + 8 * j : ℕ) : ℤ) + 11) := fun _ => six_defect _

/-! ## 5b. The `len` field for columns `k ≥ 3` (LEAN) -/

theorem demandOf_sum (L : ℕ) (h : 3 ≤ L) : (demandOf L).sum = L := by
  unfold demandOf; split_ifs <;> simp [List.sum_replicate] <;> omega

theorem colLen_ge_of (n k t : ℕ) (hk : 1 ≤ k) (h : 2 ^ t * k ≤ 2 * n) : t + 1 ≤ colLen n k := by
  unfold colLen
  have h1 : 2 ^ t ≤ 2 * n / k := (Nat.le_div_iff_mul_le (by omega)).2 h
  have h2 : t ≤ Nat.log 2 (2 * n / k) := Nat.le_log_of_pow_le (by norm_num) h1
  omega

theorem mem_colKeys {n k : ℕ} (hk : k ∈ colKeys n) : k % 2 = 1 ∧ 3 ≤ k ∧ 4 * k ≤ 2 * n := by
  simp only [colKeys, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hk
  omega

theorem pD_bounds (n : ℕ) (hn : 4096 ≤ n) : 1 ≤ pD n ∧ 8 * pD n ≤ 2 * n := by
  set s := Nat.sqrt (87 * (2 * n) / 128) with hs
  have hs1 := Nat.sqrt_le' (87 * (2 * n) / 128)
  have hs2 := Nat.lt_succ_sqrt' (87 * (2 * n) / 128)
  rw [← hs] at hs1 hs2
  have hp : pD n ≤ s ∧ s ≤ pD n + 1 := by unfold pD; rw [← hs]; split_ifs <;> omega
  have hd := Nat.div_mul_le_self (87 * (2 * n)) 128
  have hd2 := Nat.lt_div_mul_add (a := 87 * (2 * n)) (b := 128) (by norm_num)
  have hs3 : 2 ≤ s := by
    by_contra h
    interval_cases s <;> simp at hs2 <;> omega
  refine ⟨by omega, ?_⟩
  by_contra h
  have h8 : 2 * n < 8 * s := by omega
  have : 4 * n * n < 64 * (s * s) := by nlinarith
  nlinarith

/-- **len**, columns `k ≥ 3` (LEAN): each demand fills its column after the gadget cell. -/
theorem designL_len_cols (n : ℕ) (hn : 4096 ≤ n) : ∀ k ∈ colKeys n,
    (if n % 4 = 1 ∧ k = pD n then 1 else 0) + ((designL n).demand k).sum = colLen n k := by
  intro k hk
  obtain ⟨_, hk3, hk4⟩ := mem_colKeys hk
  have hL : 3 ≤ colLen n k := colLen_ge_of n k 2 (by omega) (by simpa using hk4)
  show (if n % 4 = 1 ∧ k = pD n then 1 else 0) + (demandOf (leff n k)).sum = colLen n k
  by_cases hp : n % 4 = 1 ∧ k = pD n
  · obtain ⟨h1, h8⟩ := pD_bounds n hn
    have hL4 : 4 ≤ colLen n k := colLen_ge_of n k 3 (by omega) (by rw [hp.2]; simpa using h8)
    have hl : leff n k = colLen n k - 1 := by unfold leff; rw [if_pos hp]
    rw [hl, demandOf_sum _ (by omega), if_pos hp]; omega
  · have hl : leff n k = colLen n k := by unfold leff; rw [if_neg hp]; simp
    rw [hl, demandOf_sum _ hL, if_neg hp]; simp

/-! ## 5c. `lvDistinct` and `parity` (LEAN) -/

theorem cD_ge (n : ℕ) (hn : 4096 ≤ n) : 256 ≤ cD n := by unfold cD; omega

/-- **lvDistinct** for the Design L levels -/
theorem designL_lvDistinct (n K8 K16 c' : ℕ) (hn : 4096 ≤ n) :
    ([(K8, 8), (K16, 16), (c', 4 * cD n)].map Prod.snd).Nodup := by
  have := cD_ge n hn
  simp <;> omega

theorem natAbs_eq_of {z : ℤ} {k : ℕ} (h : z = k) : z.natAbs = k := by rw [h]; rfl

theorem ctrsSw_sum (n : ℕ) (hn : 4096 ≤ n) :
    ((ctrsSw n).map fun g => (gDefect g).natAbs).sum + 4 * cD n =
    ((ctrs n).map fun g => (gDefect g).natAbs).sum + (3 * tau n - 8 * cD n + 6) := by
  have hc := cD_ge n hn
  have ht : 8 * cD n ≤ 3 * tau n := by unfold cD tau; omega
  have h0 : (gDefect (ctrSw (cS n 0) (cV n 0) (cB n 0))).natAbs = 3 * tau n - 8 * cD n + 6 :=
    natAbs_eq_of (by rw [ctrSw0_defect n hn]; push_cast [ht]; ring)
  have h1 : (gDefect (ctr (cS n 0) (cV n 0) (cB n 0))).natAbs = 4 * cD n :=
    natAbs_eq_of (by
      rw [ctrs_defect n hn _ (by
        simp only [ctrs, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩)]
      push_cast; ring)
  obtain ⟨c', hc'⟩ : ∃ c', cD n = c' + 1 := ⟨cD n - 1, by omega⟩
  unfold ctrsSw ctrs
  rw [hc', List.range_succ_eq_map]
  simp only [List.map_cons, List.sum_cons, List.map_map, ↓reduceIte, if_true]
  rw [← hc', h0, h1]
  have htail : ((List.range c').map ((fun g => (gDefect g).natAbs) ∘
        (fun j => if j = 0 then ctrSw (cS n j) (cV n j) (cB n j) else ctr (cS n j) (cV n j) (cB n j))
        ∘ Nat.succ)) =
      (List.range c').map ((fun g => (gDefect g).natAbs) ∘
        (fun j => ctr (cS n j) (cV n j) (cB n j)) ∘ Nat.succ) := by
    apply List.map_congr_left
    intro j _
    simp
  rw [htail]
  omega

/-- **parity** (LEAN): the total defect of Design L is even. -/
theorem designL_parity (n : ℕ) (hn : 4096 ≤ n) : Even (dSizes n (designL n)).sum := by
  unfold designL
  cases hsw : needSw n
  · unfold needSw at hsw
    rw [Nat.even_iff]
    simpa using hsw
  · unfold needSw at hsw
    have hodd : (dSizes n (designL0 n false)).sum % 2 = 1 := by simpa using hsw
    have key := ctrsSw_sum n hn
    have ht : 8 * cD n ≤ 3 * tau n := by unfold cD tau; omega
    have htau : tau n % 2 = 1 := by unfold tau; omega
    simp only [dSizes, designL0, atoms, Bool.false_eq_true, ↓reduceIte, List.map_append,
      List.sum_append] at hodd ⊢
    rw [Nat.even_iff]
    omega

/-! ## 5d. `ghost` (LEAN): the root `p` of Design L v4 -/

/-- **ghost** for Design L v4 (Lemma 5 of PROOF.md, the part the interface needs). -/
theorem designL_ghost (n : ℕ) (hn : 4096 ≤ n) :
    pD n ∈ colKeys n ∧ 2 * n < 4 * (pD n * pD n) ∧ pD n * pD n ≤ 2 * n := by
  obtain ⟨_, h8⟩ := pD_bounds n hn
  set X := 87 * (2 * n) / 128 with hX
  set s := Nat.sqrt X with hs
  set p := pD n with hpd
  have hs1 : s * s ≤ X := Nat.sqrt_le X
  have hs2 : X < (s + 1) * (s + 1) := Nat.lt_succ_sqrt X
  have h74 : 74 ≤ s := by
    rw [hs]; apply Nat.le_sqrt.2; rw [hX]; omega
  have hp : p ≤ s ∧ s ≤ p + 1 ∧ p % 2 = 1 := by
    rw [hpd]; unfold pD; rw [← hX, ← hs]; split_ifs <;> omega
  have e1 : p * p ≤ s * s := Nat.mul_le_mul hp.1 hp.1
  have e2 : (s + 1) * (s + 1) ≤ (p + 2) * (p + 2) := Nat.mul_le_mul (by omega) (by omega)
  have e3 : (p + 2) * (p + 2) = p * p + 4 * p + 4 := by ring
  have e4 : 73 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  refine ⟨?_, by omega, by omega⟩
  simp only [colKeys, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  omega

/-! ## 5e. `bank1`, `bank2`, `bank4` (LEAN): the coins are among the groups -/

theorem demandOf_fours (L : ℕ) (h : 11 ≤ L) : 2 ≤ ((demandOf L).filter (· == 4)).length := by
  unfold demandOf
  split_ifs <;> simp [List.filter_cons, List.filter_replicate] <;> omega

theorem colKeys_filter_le5 (n : ℕ) (hn : 4096 ≤ n) : (colKeys n).filter (· ≤ 5) = [3, 5] := by
  unfold colKeys
  obtain ⟨r, hr⟩ : ∃ r, n / 2 + 1 = 6 + r := ⟨n / 2 + 1 - 6, by omega⟩
  rw [hr, List.range_add, List.filter_append, List.filter_append]
  have h2 : ((List.map (fun x => 6 + x) (List.range r)).filter
      (fun k => k % 2 == 1 && 3 ≤ k && 4 * k ≤ 2 * n)).filter (· ≤ 5) = [] := by
    rw [List.filter_filter, List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.decide_and]
    simp
    intros
    omega
  rw [h2, List.append_nil]
  have a12 : 12 ≤ 2 * n := by omega
  have a20 : 20 ≤ 2 * n := by omega
  simp [List.range_succ, List.filter_append, List.filter_cons, a12, a20]

theorem pD_gt5 (n : ℕ) (hn : 4096 ≤ n) : 5 < pD n := by
  obtain ⟨_, h2, _⟩ := designL_ghost n hn
  by_contra h
  have : pD n * pD n ≤ 5 * pD n := Nat.mul_le_mul_right _ (by omega)
  omega

theorem qNeed_ge (n : ℕ) (hn : 4096 ≤ n) : 3 ≤ qNeed n := by
  have h5 := pD_gt5 n hn
  have hsub : ((colKeys n).filter (· ≤ 5)).Sublist (colKeys n) := List.filter_sublist
  rw [colKeys_filter_le5 n hn] at hsub
  have hle := (hsub.map (fun k => ((demandOf (leff n k)).filter (· == 4)).length)).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  have l3 : leff n 3 = colLen n 3 := by unfold leff; rw [if_neg (by omega)]; rfl
  have l5 : leff n 5 = colLen n 5 := by unfold leff; rw [if_neg (by omega)]; rfl
  have c3 : 11 ≤ colLen n 3 := colLen_ge_of n 3 10 (by omega) (by norm_num; omega)
  have c5 : 11 ≤ colLen n 5 := colLen_ge_of n 5 10 (by omega) (by norm_num; omega)
  have f3 := demandOf_fours (leff n 3) (by omega)
  have f5 := demandOf_fours (leff n 5) (by omega)
  unfold qNeed
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
  omega

theorem coins_mem (n : ℕ) (hn : 4096 ≤ n) : ∀ g ∈ coins n, g ∈ (designL n).groups := by
  intro g hg
  have hq := qNeed_ge n hn
  show g ∈ atoms n (needSw n) ++ (allq n).take (qNeed n)
  apply List.mem_append_right
  unfold allq
  obtain ⟨r, hr⟩ : ∃ r, qNeed n = (coins n).length + r := ⟨qNeed n - 3, by simp [coins]; omega⟩
  rw [List.append_assoc, hr, List.take_append]
  exact List.mem_append_left _ (by rw [List.take_of_length_le (by omega)]; exact hg)

theorem x1_pos (n : ℕ) : 1 ≤ x1 n := by unfold x1 x0 sig; omega

/-- **bank1, bank2, bank4** for Design L v4 -/
theorem designL_bank (n : ℕ) (hn : 4096 ≤ n) :
    1 ∈ dSizes n (designL n) ∧ 2 ∈ dSizes n (designL n) ∧ 1 ≤ (dSizes n (designL n)).count 4 := by
  have h1 := x1_pos n
  have m1 := coins_mem n hn (loose (x1 n) (x1 n + 3) 1) (by simp [coins])
  have m2 := coins_mem n hn (loose (x1 n + 9) (x1 n + 15) 2) (by simp [coins])
  have m4 := coins_mem n hn (loose (x1 n - 1) (x1 n + 7) 6) (by simp [coins])
  have d1 : (gDefect (loose (x1 n) (x1 n + 3) 1)).natAbs = 1 := by
    rw [loose_defect]; push_cast; ring_nf; rfl
  have d2 : (gDefect (loose (x1 n + 9) (x1 n + 15) 2)).natAbs = 2 := by
    rw [loose_defect]; push_cast; ring_nf; rfl
  have d4 : (gDefect (loose (x1 n - 1) (x1 n + 7) 6)).natAbs = 4 := by
    rw [loose_defect]; push_cast [h1]; ring_nf; rfl
  have k : ∀ g ∈ (designL n).groups, (gDefect g).natAbs ∈ dSizes n (designL n) := fun g hg =>
    List.mem_append_left _ (List.mem_map_of_mem hg)
  refine ⟨d1 ▸ k _ m1, d2 ▸ k _ m2, List.count_pos_iff.2 (d4 ▸ k _ m4)⟩

#print axioms designL_bank

/-! ## 5f. `bankLv` (LEAN): levels `[(count 8, 8), (count 16, 16), (c - 1, 4c)]` -/

theorem ctrsX_count (n : ℕ) (hn : 4096 ≤ n) (sw : Bool) :
    cD n - 1 ≤ ((if sw then ctrsSw n else ctrs n).map (fun g => (gDefect g).natAbs)).count (4 * cD n) := by
  have hc := cD_ge n hn
  obtain ⟨k, hk⟩ : ∃ k, cD n = k + 1 := ⟨cD n - 1, by omega⟩
  set T : List SignedGroup :=
    (List.range k).map fun j => ctr (cS n (j + 1)) (cV n (j + 1)) (cB n (j + 1)) with hT
  have hTmem : ∀ g ∈ T, (gDefect g).natAbs = 4 * cD n := by
    intro g hg
    have hg' : g ∈ ctrs n := by
      simp only [hT, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      simp only [ctrs, List.mem_map, List.mem_range]
      exact ⟨j + 1, by omega, rfl⟩
    rw [ctrs_defect n hn g hg']
    rfl
  have hsplit : ∃ X, (if sw then ctrsSw n else ctrs n) = X :: T := by
    cases sw
    · refine ⟨ctr (cS n 0) (cV n 0) (cB n 0), ?_⟩
      simp only [Bool.false_eq_true, ite_false, ctrs, hk, List.range_succ_eq_map, List.map_cons,
        List.map_map, hT]
      rfl
    · refine ⟨ctrSw (cS n 0) (cV n 0) (cB n 0), ?_⟩
      simp only [ite_true, ctrsSw, hk, List.range_succ_eq_map, List.map_cons, List.map_map, hT]
      simp
  obtain ⟨X, hX⟩ := hsplit
  rw [hX, List.map_cons]
  have hcnt : (T.map (fun g => (gDefect g).natAbs)).count (4 * cD n) = k := by
    rw [List.count_eq_length.mpr]
    · simp [hT]
    · intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨g, hg, rfl⟩ := hb
      exact (hTmem g hg).symm
  have := (List.sublist_cons_self (gDefect X).natAbs
    (T.map (fun g => (gDefect g).natAbs))).count_le (4 * cD n)
  omega

theorem ctrsX_sub (n : ℕ) (sw : Bool) :
    ((if sw then ctrsSw n else ctrs n).map (fun g => (gDefect g).natAbs)).Sublist
      (dSizes n (designL0 n sw)) := by
  unfold dSizes designL0 atoms
  simp only [List.map_append, List.append_assoc]
  exact (List.sublist_append_left _ _).trans
    ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))

/-- **bankLv** for Design L with levels `[(count 8, 8), (count 16, 16), (c - 1, 4c)]` -/
theorem designL_bankLv (n : ℕ) (hn : 4096 ≤ n) :
    ∀ q ∈ [((dSizes n (designL n)).count 8, 8), ((dSizes n (designL n)).count 16, 16),
      (cD n - 1, 4 * cD n)], q.1 ≤ (dSizes n (designL n)).count q.2 := by
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact le_refl _
  · exact le_refl _
  · exact (ctrsX_count n hn (needSw n)).trans ((ctrsX_sub n (needSw n)).count_le _)

#print axioms designL_bankLv

/-! ## 6. TESTED: numerical check of the remaining fields on sample `n` (`#eval`) -/

def srt (l : List ℕ) : List ℕ := l.mergeSort (fun a b => decide (a ≤ b))

def dExps (n : ℕ) (P : DPartition) : List ℕ :=
  (P.groups.flatMap id).map Prod.fst ++ P.junk ++ (if n % 4 = 1 then [P.e, 2 * P.e] else [])

def report (n : ℕ) : String :=
  let P := designL n
  let zero := P.groups.all (fun g => lhsSum g == rhsSum g)
  let cover := srt (dExps n P) == srt (expList n P.j)
  let lenk := (colKeys n).all (fun k =>
    (if n % 4 = 1 ∧ k = P.j then 1 else 0) + (P.demand k).sum == colLen n k)
  let len1 := start1 n + P.junk.length == colLen n 1
  let sm := srt (P.groups.map List.length) == srt ((colKeys n).flatMap P.demand)
  let par := (dSizes n P).sum % 2 == 0
  s!"n={n} zero={zero} cover={cover} lenk={lenk} len1={len1} sizes={sm} parity={par} m={mD n} F={FD n} H={HD n} c={cD n} a={aD n} junkRaw={(junkRaw n).length} junk1={P.junk.length} q={(allq n).length} qNeed={qNeed n} sw={needSw n} p={pD n}"

#eval report 4096
#eval report 4097
#eval report 4098
#eval report 4099
#eval report 5001
#eval report 6002
#eval report 10001

#print axioms designL_zero
#print axioms ctrs_defect
#print axioms coins_defect
#print axioms quads_defect
#print axioms designL_len_cols
#print axioms designL_lvDistinct
#print axioms designL_parity
#print axioms designL_ghost

end PowerProducts.DesignL
