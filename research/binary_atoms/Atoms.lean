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

/-! ## C. The absorber fields of `LayoutOK`, reduced to counting -/

/-- The fields of `LayoutOK` other than `parity`. -/
structure LayoutPre (n : ℕ) (L : Layout) (m t w : ℕ) : Prop where
  len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
    start1 n + L.junk.length = colLen n 1
  ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ L.j ≠ 3 ∧ 3 ∈ colKeys n ∧ 3 * L.j ≤ 2 * n ∧
    2 * n < 4 * oddPart (3 * L.j) ∧ L.g3.length ≤ colLen n 3 ∧
    lhsSum L.gj + L.e = rhsSum L.gj ∧ lhsSum L.g3 + L.e = rhsSum L.g3
  zero : ∀ k ∈ colKeys n, ∀ g ∈ L.groups k, ZeroSum g
  cover : (layoutExps n L).Perm (expList n L.j)
  bank1 : 1 ∈ layoutSizes n L
  bank2 : 2 ∈ layoutSizes n L
  bank4 : m ≤ (layoutSizes n L).count 4
  bankW : t ≤ (layoutSizes n L).count w
  wRange : 4 < w ∧ w ≤ 4 * m + 4
  maxBound : ∀ d ∈ layoutSizes n L, d ≤ 4 * m + 4 + t * w

theorem layoutOK_iff (n : ℕ) (L : Layout) (m t w : ℕ) :
    LayoutOK n L m t w ↔ LayoutPre n L m t w ∧ Even (layoutSizes n L).sum :=
  ⟨fun h => ⟨⟨h.len, h.ghost, h.zero, h.cover, h.bank1, h.bank2, h.bank4, h.bankW, h.wRange,
    h.maxBound⟩, h.parity⟩,
   fun h => ⟨h.1.len, h.1.ghost, h.1.zero, h.1.cover, h.1.bank1, h.1.bank2, h.1.bank4, h.1.bankW,
    h.1.wRange, h.1.maxBound, h.2⟩⟩

/-! ### Membership and counts (bank1, bank2, bank4, bankW) -/

theorem mem_layoutSizes_iff (n : ℕ) (L : Layout) (d : ℕ) :
    d ∈ layoutSizes n L ↔ (∃ k ∈ colKeys n, ∃ g ∈ L.groups k, (gDefect g).natAbs = d) ∨
      d ∈ junkSizes (start1 n) L.junk ∨
      (n % 4 = 1 ∧ d = (gDefect L.gj + gDefect L.g3).natAbs) := by
  unfold layoutSizes
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, or_assoc]
  split_ifs with h <;> simp [h]

/-- **bank1 / bank2**: a group of defect `±d` in some column puts `d` in the bank. -/
theorem bank_mem {n : ℕ} {L : Layout} {k : ℕ} {g : SignedGroup} {d : ℕ}
    (hk : k ∈ colKeys n) (hg : g ∈ L.groups k) (hd : (gDefect g).natAbs = d) :
    d ∈ layoutSizes n L :=
  (mem_layoutSizes_iff n L d).2 (Or.inl ⟨k, hk, g, hg, hd⟩)

theorem count_layoutSizes (n : ℕ) (L : Layout) (d : ℕ) :
    (layoutSizes n L).count d =
      ((colKeys n).map fun k => ((L.groups k).map fun g => (gDefect g).natAbs).count d).sum +
        (junkSizes (start1 n) L.junk).count d +
        (if n % 4 = 1 then [(gDefect L.gj + gDefect L.g3).natAbs] else []).count d := by
  unfold layoutSizes
  rw [List.count_append, List.count_append, List.count_flatMap]
  rfl

/-- **bank4 / bankW**, general form: per-column lower bounds `c k` on the number of groups of
defect `±d` add up. -/
theorem bank_count (n : ℕ) (L : Layout) (d : ℕ) (c : ℕ → ℕ)
    (h : ∀ k ∈ colKeys n, c k ≤ ((L.groups k).map fun g => (gDefect g).natAbs).count d) :
    ((colKeys n).map c).sum ≤ (layoutSizes n L).count d := by
  rw [count_layoutSizes]
  have := List.sum_le_sum h
  omega

theorem sum_map_ite (l : List ℕ) (P : ℕ → Bool) (r : ℕ) :
    (l.map fun k => if P k then r else 0).sum = r * (l.filter P).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
      cases P a <;> simp [Nat.mul_add]; omega

/-- **bank4 / bankW**, uniform form: every column selected by `P` holds at least `r` groups of
defect `±d`; then the bank has at least `r · #{k ∈ colKeys n : P k}` coins `d`. -/
theorem bank_count_filter (n : ℕ) (L : Layout) (d r : ℕ) (P : ℕ → Bool)
    (h : ∀ k ∈ colKeys n, P k = true →
      r ≤ ((L.groups k).map fun g => (gDefect g).natAbs).count d) :
    r * ((colKeys n).filter P).length ≤ (layoutSizes n L).count d := by
  rw [← sum_map_ite]
  apply bank_count
  intro k hk
  by_cases hP : P k = true
  · simpa [hP] using h k hk hP
  · simp [hP]

/-- counting inside one column: a sub-multiset `as` of the groups, all of defect `±d` -/
theorem count_ge_of_subperm {as gs : List SignedGroup} {d : ℕ} (h : as.Subperm gs)
    (hd : ∀ a ∈ as, (gDefect a).natAbs = d) :
    as.length ≤ (gs.map fun g => (gDefect g).natAbs).count d := by
  obtain ⟨l, hp, hs⟩ := h
  have h1 : (as.map fun g => (gDefect g).natAbs).count d ≤
      (gs.map fun g => (gDefect g).natAbs).count d := by
    rw [← (hp.map fun g => (gDefect g).natAbs).count_eq]
    exact (hs.map fun g => (gDefect g).natAbs).count_le d
  have h2 : (as.map fun g => (gDefect g).natAbs).count d = as.length := by
    rw [← List.length_map (f := fun g => (gDefect g).natAbs) (as := as), List.count_eq_length]
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact (hd a ha).symm
  omega

/-- counting inside one column: one group of defect `±d` -/
theorem count_pos_of_mem {gs : List SignedGroup} {g : SignedGroup} {d : ℕ} (hg : g ∈ gs)
    (hd : (gDefect g).natAbs = d) : 1 ≤ (gs.map fun g => (gDefect g).natAbs).count d :=
  List.count_pos_iff.2 (List.mem_map.2 ⟨g, hg, hd⟩)

/-! ### maxBound -/

theorem mem_junkSizes : ∀ (l : List ℕ) (s d : ℕ), d ∈ junkSizes s l →
    ∃ i e, s ≤ i ∧ i < s + l.length ∧ e ∈ l ∧ d = i * e
  | [], _, _, h => by simp [junkSizes] at h
  | e :: l, s, d, h => by
      simp only [junkSizes, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨s, e, le_rfl, by simp, by simp, rfl⟩
      · obtain ⟨i, e', h1, h2, h3, h4⟩ := mem_junkSizes l (s + 1) d h
        exact ⟨i, e', by omega, by simp only [List.length_cons]; omega,
          List.mem_cons_of_mem _ h3, h4⟩

/-- junk cells: position `< s + length`, exponent `≤ E` -/
theorem junkSizes_le (l : List ℕ) (s E : ℕ) (hE : ∀ e ∈ l, e ≤ E) :
    ∀ d ∈ junkSizes s l, d ≤ (s + l.length - 1) * E := by
  intro d hd
  obtain ⟨i, e, -, h2, h3, rfl⟩ := mem_junkSizes l s d hd
  exact Nat.mul_le_mul (by omega) (hE e h3)

theorem mem_expList_le {n j e : ℕ} (h : e ∈ expList n j) : 1 ≤ e ∧ e ≤ 2 * n := by
  unfold expList at h
  have := (List.mem_filter.1 h).1
  rw [List.mem_range'_1] at this
  omega

/-- every exponent of a layout with `cover` is in `[1, 2n]` -/
theorem layoutExps_le {n : ℕ} {L : Layout} (hc : (layoutExps n L).Perm (expList n L.j))
    {e : ℕ} (he : e ∈ layoutExps n L) : 1 ≤ e ∧ e ≤ 2 * n :=
  mem_expList_le (hc.mem_iff.1 he)

theorem junk_mem_layoutExps {n : ℕ} {L : Layout} {e : ℕ} (he : e ∈ L.junk) :
    e ∈ layoutExps n L := by
  unfold layoutExps
  exact List.mem_append_left _ (List.mem_append_right _ he)

theorem group_mem_layoutExps {n : ℕ} {L : Layout} {k : ℕ} {g : SignedGroup} {t : ℕ × Bool}
    (hk : k ∈ colKeys n) (hg : g ∈ L.groups k) (ht : t ∈ g) : t.1 ∈ layoutExps n L := by
  unfold layoutExps
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_flatMap.2 ⟨k, hk, List.mem_map.2 ⟨t, ?_, rfl⟩⟩
  exact List.mem_flatMap.2 ⟨g, hg, ht⟩

/-- **Junk bound from `len` and `cover`**: every junk cell has size `≤ log₂(2n) · 2n`. -/
theorem junk_le_of_len_cover {n : ℕ} {L : Layout}
    (hlen : start1 n + L.junk.length = colLen n 1)
    (hc : (layoutExps n L).Perm (expList n L.j)) :
    ∀ d ∈ junkSizes (start1 n) L.junk, d ≤ Nat.log 2 (2 * n) * (2 * n) := by
  intro d hd
  have := junkSizes_le L.junk (start1 n) (2 * n)
    (fun e he => (layoutExps_le hc (junk_mem_layoutExps he)).2) d hd
  rw [hlen] at this
  simpa [colLen] using this

/-- **maxBound** from a bound on the groups, on the junk cells and on the ghost. -/
theorem maxBound_of (n : ℕ) (L : Layout) (B : ℕ)
    (hg : ∀ k ∈ colKeys n, ∀ g ∈ L.groups k, (gDefect g).natAbs ≤ B)
    (hj : ∀ d ∈ junkSizes (start1 n) L.junk, d ≤ B)
    (hgh : n % 4 = 1 → (gDefect L.gj + gDefect L.g3).natAbs ≤ B) :
    ∀ d ∈ layoutSizes n L, d ≤ B := by
  intro d hd
  rcases (mem_layoutSizes_iff n L d).1 hd with ⟨k, hk, g, hgm, rfl⟩ | h | ⟨h4, rfl⟩
  · exact hg k hk g hgm
  · exact hj d h
  · exact hgh h4

/-- Generic bound for a group of a layout with `zero` and `cover`:
`2·|defect| ≤ (len − 1)·len·2n`. -/
theorem group_size_le_of_cover {n : ℕ} {L : Layout}
    (hz : ∀ k ∈ colKeys n, ∀ g ∈ L.groups k, ZeroSum g)
    (hc : (layoutExps n L).Perm (expList n L.j)) {k : ℕ} {g : SignedGroup}
    (hk : k ∈ colKeys n) (hg : g ∈ L.groups k) :
    2 * (gDefect g).natAbs ≤ (g.length - 1) * (g.length * (2 * n)) :=
  two_natAbs_gDefect_le (hz k hk g hg) (2 * n)
    fun _ ht => (layoutExps_le hc (group_mem_layoutExps hk hg ht)).2

/-! ### parity -/

theorem sum_flatMap_nat (l : List ℕ) (f : ℕ → List ℕ) :
    (l.flatMap f).sum = (l.map fun k => (f k).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_layoutSizes (n : ℕ) (L : Layout) :
    (layoutSizes n L).sum =
      ((colKeys n).map fun k => ((L.groups k).map fun g => (gDefect g).natAbs).sum).sum +
        (junkSizes (start1 n) L.junk).sum +
        (if n % 4 = 1 then (gDefect L.gj + gDefect L.g3).natAbs else 0) := by
  unfold layoutSizes
  rw [List.sum_append, List.sum_append, sum_flatMap_nat]
  split_ifs <;> simp

/-- A sum of naturals is even iff the number of odd terms is even. -/
theorem even_sum_iff (l : List ℕ) : Even l.sum ↔ Even (l.countP fun x => x % 2 == 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.sum_cons, List.countP_cons, Nat.even_add, Nat.even_add, ih]
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · simp [h, Nat.even_iff]
      · simp [h, Nat.even_iff]

/-- **parity** as a count: the number of items of odd defect is even. -/
theorem parity_iff (n : ℕ) (L : Layout) :
    Even (layoutSizes n L).sum ↔ Even ((layoutSizes n L).countP fun x => x % 2 == 1) :=
  even_sum_iff _

/-! ### The parity switch

If the total is odd, one group `g` is replaced by a rearrangement `g'` of the same exponents whose
defect has the other parity (e.g. the triple `T1` from defect `a` to defect `4a`). -/

/-- replace the groups of one column -/
def Layout.setCol (L : Layout) (k₀ : ℕ) (gs : List SignedGroup) : Layout :=
  { L with groups := fun k => if k = k₀ then gs else L.groups k }

theorem colKeys_nodup (n : ℕ) : (colKeys n).Nodup := List.nodup_range.filter _

theorem flatMap_switch {α : Type*} {l : List ℕ} (hl : l.Nodup) {k₀ : ℕ} (hk : k₀ ∈ l)
    (F F' : ℕ → List α) (hF : ∀ k, k ≠ k₀ → F' k = F k) {x y : α} {R₀ : List α}
    (hx : (F k₀).Perm (x :: R₀)) (hy : (F' k₀).Perm (y :: R₀)) :
    ∃ R, (l.flatMap F).Perm (x :: R) ∧ (l.flatMap F').Perm (y :: R) := by
  have hp : l.Perm (k₀ :: l.erase k₀) := List.perm_cons_erase hk
  have hE : (l.erase k₀).flatMap F' = (l.erase k₀).flatMap F := by
    apply List.flatMap_congr
    intro k hk'
    exact hF k (hl.mem_erase_iff.1 hk').1
  refine ⟨R₀ ++ (l.erase k₀).flatMap F, ?_, ?_⟩
  · refine (hp.flatMap_right F).trans ?_
    rw [List.flatMap_cons]
    exact hx.append_right _
  · refine (hp.flatMap_right F').trans ?_
    rw [List.flatMap_cons, hE]
    exact hy.append_right _

/-- **Parity switch.** All fields but `parity` hold for `L`; some group `g` of column `k₀` has a
rearrangement `g'` (same exponents, zero-sum) whose defect has the other parity, is not one of
the bank values and stays below the bound. Then `L` or the switched layout satisfies `LayoutOK`. -/
theorem layoutOK_parity_switch {n : ℕ} {L : Layout} {m t w k₀ : ℕ}
    {pre post : List SignedGroup} {g g' : SignedGroup}
    (H : LayoutPre n L m t w) (hk : k₀ ∈ colKeys n) (hgs : L.groups k₀ = pre ++ g :: post)
    (hlen : g'.length = g.length) (hz : ZeroSum g')
    (hex : (g'.map Prod.fst).Perm (g.map Prod.fst))
    (hodd : Odd ((gDefect g).natAbs + (gDefect g').natAbs))
    (h1 : (gDefect g).natAbs ≠ 1) (h2 : (gDefect g).natAbs ≠ 2) (h4 : (gDefect g).natAbs ≠ 4)
    (hw : (gDefect g).natAbs ≠ w) (hB : (gDefect g').natAbs ≤ 4 * m + 4 + t * w) :
    LayoutOK n L m t w ∨ LayoutOK n (L.setCol k₀ (pre ++ g' :: post)) m t w := by
  by_cases hpar : Even (layoutSizes n L).sum
  · exact Or.inl ((layoutOK_iff n L m t w).2 ⟨H, hpar⟩)
  right
  have hk0 : (L.setCol k₀ (pre ++ g' :: post)).groups k₀ = pre ++ g' :: post := by
    simp [Layout.setCol]
  have hne : ∀ k, k ≠ k₀ → (L.setCol k₀ (pre ++ g' :: post)).groups k = L.groups k := by
    intro k hk'; simp [Layout.setCol, hk']
  -- the two size lists differ in one entry
  obtain ⟨T, hT, hT'⟩ : ∃ T, (layoutSizes n L).Perm ((gDefect g).natAbs :: T) ∧
      (layoutSizes n (L.setCol k₀ (pre ++ g' :: post))).Perm ((gDefect g').natAbs :: T) := by
    obtain ⟨R, hR, hR'⟩ := flatMap_switch (colKeys_nodup n) hk
      (fun k => (L.groups k).map fun g => (gDefect g).natAbs)
      (fun k => ((L.setCol k₀ (pre ++ g' :: post)).groups k).map fun g => (gDefect g).natAbs)
      (fun k hk' => by rw [hne k hk'])
      (x := (gDefect g).natAbs) (y := (gDefect g').natAbs)
      (R₀ := (pre ++ post).map fun g => (gDefect g).natAbs)
      (by rw [hgs]; exact List.perm_middle.map _)
      (by rw [hk0]; exact List.perm_middle.map _)
    refine ⟨R ++ junkSizes (start1 n) L.junk ++
      (if n % 4 = 1 then [(gDefect L.gj + gDefect L.g3).natAbs] else []), ?_, ?_⟩
    · exact (hR.append_right _).append_right _
    · exact (hR'.append_right _).append_right _
  have hmem : ∀ c, (gDefect g).natAbs ≠ c → c ∈ layoutSizes n L →
      c ∈ layoutSizes n (L.setCol k₀ (pre ++ g' :: post)) := by
    intro c hc hin
    rcases List.mem_cons.1 (hT.mem_iff.1 hin) with h | h
    · exact absurd h.symm hc
    · exact hT'.mem_iff.2 (List.mem_cons_of_mem _ h)
  have hcount : ∀ c, (gDefect g).natAbs ≠ c → (layoutSizes n L).count c ≤
      (layoutSizes n (L.setCol k₀ (pre ++ g' :: post))).count c := by
    intro c hc
    rw [hT.count_eq, hT'.count_eq, List.count_cons_of_ne hc]
    exact List.count_le_count_cons
  refine (layoutOK_iff _ _ _ _ _).2 ⟨⟨⟨?_, H.len.2⟩, H.ghost, ?_, ?_, hmem 1 h1 H.bank1,
    hmem 2 h2 H.bank2, H.bank4.trans (hcount 4 h4), H.bankW.trans (hcount w hw), H.wRange, ?_⟩, ?_⟩
  · intro k hk'
    have := H.len.1 k hk'
    by_cases hkk : k = k₀
    · subst hkk
      rw [hgs] at this
      rw [hk0]
      have e : ((pre ++ g' :: post).map List.length).sum =
          ((pre ++ g :: post).map List.length).sum := by simp [hlen]
      rw [e]
      exact this
    · rw [hne k hkk]; exact this
  · intro k hk' g'' hg''
    by_cases hkk : k = k₀
    · subst hkk
      rw [hk0] at hg''
      rcases List.mem_append.1 hg'' with h | h
      · exact H.zero k hk g'' (by rw [hgs]; exact List.mem_append_left _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact hz
        · exact H.zero k hk g''
            (by rw [hgs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    · rw [hne k hkk] at hg''; exact H.zero k hk' g'' hg''
  · refine List.Perm.trans ?_ H.cover
    unfold layoutExps
    refine ((List.Perm.flatMap_left _ ?_).append_right _).append_right _
    intro k _
    by_cases hkk : k = k₀
    · subst hkk
      rw [hk0, hgs]
      simp only [List.flatMap_append, List.flatMap_cons, List.map_append, id]
      exact (List.Perm.refl _).append (hex.append (List.Perm.refl _))
    · rw [hne k hkk]
  · intro d hd
    rcases List.mem_cons.1 (hT'.mem_iff.1 hd) with rfl | h
    · exact hB
    · exact H.maxBound d (hT.mem_iff.2 (List.mem_cons_of_mem _ h))
  · rw [hT.sum_eq, List.sum_cons] at hpar
    rw [hT'.sum_eq, List.sum_cons]
    rw [Nat.even_iff] at hpar ⊢
    rw [Nat.odd_iff] at hodd
    omega

/-! ### Assembly: `LayoutPre` from counting conditions -/

/-- **Absorber fields by counting.** Given `len`, `ghost`, `zero`, `cover` and:
* one group of defect `±1` and one of defect `±2`;
* per-column lower bounds `c4 k`, `cw k` for the number of groups of defect `±4`, `±w`, with
  `m ≤ Σ c4` and `t ≤ Σ cw`;
* `4 < w ≤ 4m + 4`;
* every group, the ghost, and `log₂(2n)·2n` (for the junk cells) are `≤ 4m + 4 + t·w`;
then all fields of `LayoutOK` except `parity` hold. -/
theorem layoutPre_of_counts {n : ℕ} {L : Layout} {m t w : ℕ}
    (len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
      start1 n + L.junk.length = colLen n 1)
    (ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ L.j ≠ 3 ∧ 3 ∈ colKeys n ∧ 3 * L.j ≤ 2 * n ∧
      2 * n < 4 * oddPart (3 * L.j) ∧ L.g3.length ≤ colLen n 3 ∧
      lhsSum L.gj + L.e = rhsSum L.gj ∧ lhsSum L.g3 + L.e = rhsSum L.g3)
    (zero : ∀ k ∈ colKeys n, ∀ g ∈ L.groups k, ZeroSum g)
    (cover : (layoutExps n L).Perm (expList n L.j))
    {k1 k2 : ℕ} {g1 g2 : SignedGroup}
    (hk1 : k1 ∈ colKeys n) (hg1 : g1 ∈ L.groups k1) (hd1 : (gDefect g1).natAbs = 1)
    (hk2 : k2 ∈ colKeys n) (hg2 : g2 ∈ L.groups k2) (hd2 : (gDefect g2).natAbs = 2)
    (c4 cw : ℕ → ℕ)
    (h4 : ∀ k ∈ colKeys n, c4 k ≤ ((L.groups k).map fun g => (gDefect g).natAbs).count 4)
    (hm : m ≤ ((colKeys n).map c4).sum)
    (hw : ∀ k ∈ colKeys n, cw k ≤ ((L.groups k).map fun g => (gDefect g).natAbs).count w)
    (ht : t ≤ ((colKeys n).map cw).sum)
    (wRange : 4 < w ∧ w ≤ 4 * m + 4)
    (hgB : ∀ k ∈ colKeys n, ∀ g ∈ L.groups k, (gDefect g).natAbs ≤ 4 * m + 4 + t * w)
    (hjB : Nat.log 2 (2 * n) * (2 * n) ≤ 4 * m + 4 + t * w)
    (hghB : n % 4 = 1 → (gDefect L.gj + gDefect L.g3).natAbs ≤ 4 * m + 4 + t * w) :
    LayoutPre n L m t w :=
  ⟨len, ghost, zero, cover, bank_mem hk1 hg1 hd1, bank_mem hk2 hg2 hd2,
    hm.trans (bank_count n L 4 c4 h4), ht.trans (bank_count n L w cw hw), wRange,
    maxBound_of n L _ hgB (fun d hd => (junk_le_of_len_cover len.2 cover d hd).trans hjB) hghB⟩

end PowerProducts.BinaryObligations
