import PowerProducts.Basic
import Mathlib.Tactic

/-!
# Binary design: the atoms library (research/binary_atoms, agent L1; scratch, not in the library)

Vocabulary: the FROZEN interface `research/binary_final/Obligations.lean` (branch
`exp/binary-final`, commit c5e6c24). Its `Defs` section and `LayoutOK` are copied verbatim below
(research files cannot import each other); everything after the line
`L1: atoms library` is new and can be pasted after the interface.

Contents (all LEAN; `#print axioms` at the end):

* **A. Calculus.** `defectAt_add` / `defectAt_shift` (a group moved by `r` positions changes its
  defect by `r · (signed sum)`), `defectAt_of_zeroSum` (**shift invariance**: a zero-sum group has
  the same defect wherever it is placed), `defectAt_append`, `gDefect_append` (**composition**:
  the defect of several atoms placed one after the other is the sum of their defects),
  `gDefect_flip`, `gDefect_reverse`, `natAbs_gDefect_le` (crude bound).
* **B. Atoms** with zero-sum identity and exact defect: triples (`gT1A` a, `gT1B` 4a, `gT1C` 5a,
  `gTri` u, general `gTriG`), fives (`gFive` 0, `gFiveB` 8, `gFiveC` 6, `gFiveD` 10), near-triple
  five (`gNearA`, `gNearB`), squares/quads in their four parallelogram placements (`gQuad` w−2d,
  `gQuadB` 2w−d, `gQuadC` w+2d, `gQuadD` 2w+d; the coin squares are `gQuad x 1 3` (1),
  `gQuad x 1 4` (2), `gQuadB x 1 4` (7)), six (`gSix`, general `gSixG`), E2's sevens
  (`gSevenA`, `gSevenB`) and D5 (= two fives).
* **C. Absorber fields of `LayoutOK`** reduced to counting: `bank_mem`, `bank_count`,
  `bank_count_filter`, `maxBound_of`, `parity_iff`, `parity_switch`, and the assembly
  `layoutOK_of_counts`.
* **D. Counting columns**: `mem_colKeys`, `colLen_eq_iff`, `colKeys_count_interval`.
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
  (decide (4 * oddPart x ≤ 2 * n) && !(n % 4 == 2 && x == 1)) || (n % 4 == 1 && x == 3 * j)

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
  /-- ghost data (used only when `n % 4 = 1`) -/
  j : ℕ
  e : ℕ
  gj : SignedGroup
  g3 : SignedGroup

/-- first free position of column `k` (after the ghost cells) -/
def colStart (n : ℕ) (L : Layout) (k : ℕ) : ℕ :=
  if n % 4 = 1 then (if k = L.j then L.gj.length else if k = 3 then L.g3.length else 0) else 0

/-- all exponents used by the layout -/
def layoutExps (n : ℕ) (L : Layout) : List ℕ :=
  (colKeys n).flatMap (fun k => ((L.groups k).flatMap id).map Prod.fst) ++ L.junk ++
    (if n % 4 = 1 then L.e :: (L.gj.map Prod.fst ++ L.g3.map Prod.fst) else [])

/-- the defect sizes of all flippable items: groups, junk cells, ghost -/
def layoutSizes (n : ℕ) (L : Layout) : List ℕ :=
  (colKeys n).flatMap (fun k => (L.groups k).map (fun g => (gDefect g).natAbs)) ++
    junkSizes (start1 n) L.junk ++
    (if n % 4 = 1 then [(gDefect L.gj + gDefect L.g3).natAbs] else [])

/-! ## Construction-specific obligations: `LayoutOK n L` -/

structure LayoutOK (n : ℕ) (L : Layout) (m t w : ℕ) : Prop where
  /-- **len** (counting): each column is filled exactly; column 1 too -/
  len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
    start1 n + L.junk.length = colLen n 1
  /-- **ghost** (arithmetic): for `n ≡ 1 (mod 4)`, `j ∈ colKeys n`, `j ≠ 3`, `3 ∈ colKeys n`,
  `3j` is not a binary base, and the ghost groups are short by `e` on the left -/
  ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ L.j ≠ 3 ∧ 3 ∈ colKeys n ∧ 3 * L.j ≤ 2 * n ∧
    2 * n < 4 * oddPart (3 * L.j) ∧ L.g3.length ≤ colLen n 3 ∧
    lhsSum L.gj + L.e = rhsSum L.gj ∧ lhsSum L.g3 + L.e = rhsSum L.g3
  /-- **zero** (identities): every group of a column `k ≥ 3` is zero-sum -/
  zero : ∀ k ∈ colKeys n, ∀ g ∈ L.groups k, ZeroSum g
  /-- **cover** (exact cover): the exponents used are exactly `expList n L.j` -/
  cover : (layoutExps n L).Perm (expList n L.j)
  /-- **bank** (absorber): defects 1 and 2, `m` defects 4, `t` defects `w` -/
  bank1 : 1 ∈ layoutSizes n L
  bank2 : 2 ∈ layoutSizes n L
  bank4 : m ≤ (layoutSizes n L).count 4
  bankW : t ≤ (layoutSizes n L).count w
  wRange : 4 < w ∧ w ≤ 4 * m + 4
  /-- **maxBound** (absorber): every defect is at most `4m + 4 + t·w` -/
  maxBound : ∀ d ∈ layoutSizes n L, d ≤ 4 * m + 4 + t * w
  /-- **parity** (absorber): the total defect is even -/
  parity : Even (layoutSizes n L).sum

/-! # L1: atoms library (everything below is new) -/

/-! ## A. Calculus of signed groups -/

@[simp] theorem lhsSum_nil : lhsSum [] = 0 := rfl

@[simp] theorem rhsSum_nil : rhsSum [] = 0 := rfl

@[simp] theorem lhsSum_cons_true (e : ℕ) (g : SignedGroup) :
    lhsSum ((e, true) :: g) = e + lhsSum g := by simp [lhsSum]

@[simp] theorem lhsSum_cons_false (e : ℕ) (g : SignedGroup) :
    lhsSum ((e, false) :: g) = lhsSum g := by simp [lhsSum]

@[simp] theorem rhsSum_cons_true (e : ℕ) (g : SignedGroup) :
    rhsSum ((e, true) :: g) = rhsSum g := by simp [rhsSum]

@[simp] theorem rhsSum_cons_false (e : ℕ) (g : SignedGroup) :
    rhsSum ((e, false) :: g) = e + rhsSum g := by simp [rhsSum]

theorem lhsSum_append (g h : SignedGroup) : lhsSum (g ++ h) = lhsSum g + lhsSum h := by
  simp [lhsSum]

theorem rhsSum_append (g h : SignedGroup) : rhsSum (g ++ h) = rhsSum g + rhsSum h := by
  simp [rhsSum]

/-- signed sum of a group: right minus left (zero for a zero-sum group) -/
def sSum (g : SignedGroup) : ℤ := (rhsSum g : ℤ) - lhsSum g

theorem zeroSum_iff (g : SignedGroup) : ZeroSum g ↔ sSum g = 0 := by
  unfold ZeroSum sSum; omega

@[simp] theorem defectAt_nil (s : ℕ) : defectAt s [] = 0 := rfl

@[simp] theorem defectAt_cons_true (s e : ℕ) (g : SignedGroup) :
    defectAt s ((e, true) :: g) = -((s : ℤ) * e) + defectAt (s + 1) g := by
  simp [defectAt]

@[simp] theorem defectAt_cons_false (s e : ℕ) (g : SignedGroup) :
    defectAt s ((e, false) :: g) = (s : ℤ) * e + defectAt (s + 1) g := by
  simp [defectAt]

/-- Moving a group by `r` positions changes its defect by `r · (signed sum)`. -/
theorem defectAt_add : ∀ (g : SignedGroup) (s r : ℕ),
    defectAt (s + r) g = defectAt s g + r * sSum g
  | [], _, _ => by simp [sSum]
  | (e, true) :: g, s, r => by
      have ih := defectAt_add g (s + 1) r
      rw [show s + 1 + r = s + r + 1 by ring] at ih
      simp only [defectAt_cons_true, ih, sSum, lhsSum_cons_true, rhsSum_cons_true]
      push_cast; ring
  | (e, false) :: g, s, r => by
      have ih := defectAt_add g (s + 1) r
      rw [show s + 1 + r = s + r + 1 by ring] at ih
      simp only [defectAt_cons_false, ih, sSum, lhsSum_cons_false, rhsSum_cons_false]
      push_cast; ring

theorem defectAt_shift (g : SignedGroup) (s : ℕ) : defectAt s g = gDefect g + s * sSum g := by
  have := defectAt_add g 0 s
  rwa [Nat.zero_add] at this

/-- **Shift invariance.** A zero-sum group has the same 2-adic defect wherever it is placed. -/
theorem defectAt_of_zeroSum {g : SignedGroup} (h : ZeroSum g) (s : ℕ) :
    defectAt s g = gDefect g := by
  rw [defectAt_shift, (zeroSum_iff g).1 h]; simp

theorem defectAt_append : ∀ (g h : SignedGroup) (s : ℕ),
    defectAt s (g ++ h) = defectAt s g + defectAt (s + g.length) h
  | [], h, s => by simp
  | (e, true) :: g, h, s => by
      have ih := defectAt_append g h (s + 1)
      rw [show s + 1 + g.length = s + (g.length + 1) by ring] at ih
      simp only [List.cons_append, defectAt_cons_true, ih, List.length_cons]; ring
  | (e, false) :: g, h, s => by
      have ih := defectAt_append g h (s + 1)
      rw [show s + 1 + g.length = s + (g.length + 1) by ring] at ih
      simp only [List.cons_append, defectAt_cons_false, ih, List.length_cons]; ring

theorem zeroSum_append {g h : SignedGroup} (hg : ZeroSum g) (hh : ZeroSum h) :
    ZeroSum (g ++ h) := by
  unfold ZeroSum at *; rw [lhsSum_append, rhsSum_append, hg, hh]

/-- **Composition of two atoms**: placed one after the other, the defects add. -/
theorem gDefect_append (g : SignedGroup) {h : SignedGroup} (hh : ZeroSum h) :
    gDefect (g ++ h) = gDefect g + gDefect h := by
  unfold gDefect
  rw [defectAt_append, Nat.zero_add, defectAt_of_zeroSum hh]; rfl

theorem zeroSum_flatten : ∀ (as : List SignedGroup), (∀ a ∈ as, ZeroSum a) →
    ZeroSum (as.flatMap id)
  | [], _ => rfl
  | a :: as, h => by
      rw [List.flatMap_cons]
      exact zeroSum_append (h a List.mem_cons_self)
        (zeroSum_flatten as fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Composition.** A column (or part of one) filled by zero-sum atoms, one after the other,
is zero-sum and its defect is the sum of the atoms' own defects. -/
theorem gDefect_flatten : ∀ (as : List SignedGroup), (∀ a ∈ as, ZeroSum a) →
    gDefect (as.flatMap id) = (as.map gDefect).sum
  | [], _ => rfl
  | a :: as, h => by
      have h' : ∀ b ∈ as, ZeroSum b := fun b hb => h b (List.mem_cons_of_mem _ hb)
      rw [List.flatMap_cons, List.map_cons, List.sum_cons, id,
        gDefect_append a (zeroSum_flatten as h'), gDefect_flatten as h']

/-- the same placed anywhere -/
theorem defectAt_flatten (as : List SignedGroup) (h : ∀ a ∈ as, ZeroSum a) (s : ℕ) :
    defectAt s (as.flatMap id) = (as.map gDefect).sum := by
  rw [defectAt_of_zeroSum (zeroSum_flatten as h), gDefect_flatten as h]

/-- exchanging the sides of a group -/
def gFlip (g : SignedGroup) : SignedGroup := g.map fun t => (t.1, !t.2)

theorem defectAt_flip : ∀ (g : SignedGroup) (s : ℕ), defectAt s (gFlip g) = -defectAt s g
  | [], _ => by simp [gFlip]
  | (e, true) :: g, s => by
      have ih := defectAt_flip g (s + 1)
      simp only [gFlip, List.map_cons, Bool.not_true, defectAt_cons_false,
        defectAt_cons_true] at ih ⊢
      rw [ih]; ring
  | (e, false) :: g, s => by
      have ih := defectAt_flip g (s + 1)
      simp only [gFlip, List.map_cons, Bool.not_false, defectAt_cons_false,
        defectAt_cons_true] at ih ⊢
      rw [ih]; ring

theorem gDefect_flip (g : SignedGroup) : gDefect (gFlip g) = -gDefect g := defectAt_flip g 0

theorem lhsSum_flip : ∀ g : SignedGroup, lhsSum (gFlip g) = rhsSum g
  | [] => rfl
  | (e, true) :: g => by
      have := lhsSum_flip g
      simp only [gFlip, List.map_cons, Bool.not_true] at this ⊢
      simp [this]
  | (e, false) :: g => by
      have := lhsSum_flip g
      simp only [gFlip, List.map_cons, Bool.not_false] at this ⊢
      simp [this]

theorem rhsSum_flip : ∀ g : SignedGroup, rhsSum (gFlip g) = lhsSum g
  | [] => rfl
  | (e, true) :: g => by
      have := rhsSum_flip g
      simp only [gFlip, List.map_cons, Bool.not_true] at this ⊢
      simp [this]
  | (e, false) :: g => by
      have := rhsSum_flip g
      simp only [gFlip, List.map_cons, Bool.not_false] at this ⊢
      simp [this]

theorem zeroSum_flip {g : SignedGroup} (h : ZeroSum g) : ZeroSum (gFlip g) := by
  unfold ZeroSum at *; rw [lhsSum_flip, rhsSum_flip, h]

/-- Crude bound: both sides contribute at most `(s + length − 1) · (side sum)`. -/
theorem defectAt_bounds : ∀ (g : SignedGroup) (s : ℕ),
    -(((s + g.length - 1) * lhsSum g : ℕ) : ℤ) ≤ defectAt s g ∧
      defectAt s g ≤ (((s + g.length - 1) * rhsSum g : ℕ) : ℤ)
  | [], s => by simp
  | (e, true) :: g, s => by
      obtain ⟨h1, h2⟩ := defectAt_bounds g (s + 1)
      have e1 : s + 1 + g.length - 1 = s + g.length := by omega
      have e2 : s + (g.length + 1) - 1 = s + g.length := by omega
      simp only [defectAt_cons_true, lhsSum_cons_true, rhsSum_cons_true, List.length_cons, e1,
        e2] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      constructor
      · nlinarith [Int.natCast_nonneg e, Int.natCast_nonneg g.length]
      · nlinarith [Int.natCast_nonneg e, Int.natCast_nonneg s]
  | (e, false) :: g, s => by
      obtain ⟨h1, h2⟩ := defectAt_bounds g (s + 1)
      have e1 : s + 1 + g.length - 1 = s + g.length := by omega
      have e2 : s + (g.length + 1) - 1 = s + g.length := by omega
      simp only [defectAt_cons_false, lhsSum_cons_false, rhsSum_cons_false, List.length_cons, e1,
        e2] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      constructor
      · nlinarith [Int.natCast_nonneg e, Int.natCast_nonneg s]
      · nlinarith [Int.natCast_nonneg e, Int.natCast_nonneg g.length]

/-- **Crude size bound** for a zero-sum group: `|defect| ≤ (length − 1) · (side sum)`. -/
theorem natAbs_gDefect_le {g : SignedGroup} (h : ZeroSum g) :
    (gDefect g).natAbs ≤ (g.length - 1) * lhsSum g := by
  obtain ⟨h1, h2⟩ := defectAt_bounds g 0
  unfold ZeroSum at h
  rw [← h, Nat.zero_add] at h2
  rw [Nat.zero_add] at h1
  unfold gDefect
  omega

/-- If every exponent is at most `E`, a zero-sum group of length `ℓ` has `|defect| ≤ (ℓ−1)·ℓ·E/2`
(stated without division). -/
theorem lhsSum_add_rhsSum_le : ∀ (g : SignedGroup) (E : ℕ), (∀ t ∈ g, t.1 ≤ E) →
    lhsSum g + rhsSum g ≤ g.length * E
  | [], _, _ => by simp
  | (e, true) :: g, E, h => by
      have := lhsSum_add_rhsSum_le g E fun t ht => h t (List.mem_cons_of_mem _ ht)
      have := h (e, true) List.mem_cons_self
      simp only [lhsSum_cons_true, rhsSum_cons_true, List.length_cons] at *
      nlinarith
  | (e, false) :: g, E, h => by
      have := lhsSum_add_rhsSum_le g E fun t ht => h t (List.mem_cons_of_mem _ ht)
      have := h (e, false) List.mem_cons_self
      simp only [lhsSum_cons_false, rhsSum_cons_false, List.length_cons] at *
      nlinarith

theorem two_natAbs_gDefect_le {g : SignedGroup} (h : ZeroSum g) (E : ℕ)
    (hE : ∀ t ∈ g, t.1 ≤ E) : 2 * (gDefect g).natAbs ≤ (g.length - 1) * (g.length * E) := by
  have h1 := natAbs_gDefect_le h
  have h2 := lhsSum_add_rhsSum_le g E hE
  unfold ZeroSum at h
  have h3 : 2 * lhsSum g ≤ g.length * E := by omega
  calc 2 * (gDefect g).natAbs ≤ 2 * ((g.length - 1) * lhsSum g) := by omega
    _ = (g.length - 1) * (2 * lhsSum g) := by ring
    _ ≤ (g.length - 1) * (g.length * E) := Nat.mul_le_mul_left _ h3

end PowerProducts.BinaryObligations
