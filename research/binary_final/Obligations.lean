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
