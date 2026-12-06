import PowerProducts.Basic
import Mathlib.Tactic

/-!
# Exact-cover engine for the binary design (research/binary_cover; scratch, not in the library)

Goal: turn "the cells are a bounded number of explicit pieces, each an interval condition plus a
congruence" into the permutation statement of the specification,
`isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true`, or into
`(layoutExps n L).Perm (expList n L.j)` of `research/binary_final/Obligations.lean`.

## Part 1: generic criteria
* `isPermOfRange_of_nodup_mem`: nodup + membership `1 ≤ x ≤ m`  ⇒ `isPermOfRange`.
* `isPermOfRange_of_cover`: length `≤ m` + every `x ∈ [1, m]` occurs ⇒ `isPermOfRange`
  (no nodup, no disjointness: counting replaces them).
* `isPermOfRange_congr`: `isPermOfRange` only depends on the list up to `List.Perm`.
* `perm_of_nodup_mem`, `perm_of_cover`: the same with an arbitrary nodup target list.

## Part 2: pieces
* `Piece`: cells, a membership predicate, `mem`, `nodup`.
* `perm_of_pieces`: pairwise disjoint predicates whose union is the target ⇒ the concatenation is
  a permutation of the target. `isPermOfRange_of_pieces`: the target `1..m`.
* `O2_exactCover_proof`: obligation O2 of `research/binary_final/Obligations.lean`, verbatim.
-/

namespace PowerProducts.Cover

open PowerProducts

/-! ## Part 1: generic criteria -/

/-- Two nodup lists with the same members are permutations of each other (restated). -/
theorem perm_of_nodup_mem {xs target : List ℕ} (hnd : xs.Nodup) (ht : target.Nodup)
    (hmem : ∀ x, x ∈ xs ↔ x ∈ target) : xs.Perm target :=
  (List.perm_ext_iff_of_nodup hnd ht).mpr hmem

/-- Counting version: a list that is not longer than the nodup target and contains every element
of the target is a permutation of it. No nodup or disjointness hypothesis on `xs`. -/
theorem perm_of_cover {xs target : List ℕ} (ht : target.Nodup)
    (hlen : xs.length ≤ target.length) (hcov : ∀ x ∈ target, x ∈ xs) : xs.Perm target :=
  ((List.subperm_of_subset ht hcov).perm_of_length_le hlen).symm

/-- **Generic theorem.** A nodup list whose members are exactly `1, …, m` passes the
specification's check `isPermOfRange`. -/
theorem isPermOfRange_of_nodup_mem {xs : List ℕ} {m : ℕ} (hnd : xs.Nodup)
    (hmem : ∀ x, x ∈ xs ↔ 1 ≤ x ∧ x ≤ m) : isPermOfRange xs m = true := by
  rw [isPermOfRange_iff]
  refine perm_of_nodup_mem hnd List.nodup_range' (fun x => ?_)
  rw [hmem, List.mem_range'_1]
  omega

/-- **Generic theorem, counting version.** At most `m` entries, and every `x ∈ [1, m]` occurs. -/
theorem isPermOfRange_of_cover {xs : List ℕ} {m : ℕ} (hlen : xs.length ≤ m)
    (hcov : ∀ x, 1 ≤ x → x ≤ m → x ∈ xs) : isPermOfRange xs m = true := by
  rw [isPermOfRange_iff]
  refine perm_of_cover List.nodup_range' (by simpa using hlen) (fun x hx => ?_)
  rw [List.mem_range'_1] at hx
  exact hcov x hx.1 (by omega)

/-- `isPermOfRange` is invariant under permutations of the list. -/
theorem isPermOfRange_congr {xs ys : List ℕ} {m : ℕ} (h : xs.Perm ys) :
    isPermOfRange xs m = isPermOfRange ys m := by
  rw [Bool.eq_iff_iff, isPermOfRange_iff, isPermOfRange_iff]
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

/-- Transfer along a permutation. -/
theorem isPermOfRange_of_perm {xs ys : List ℕ} {m : ℕ} (h : xs.Perm ys)
    (hy : isPermOfRange ys m = true) : isPermOfRange xs m = true := by
  rw [isPermOfRange_congr h]; exact hy

/-- The flattened pairs are, up to order, the first components followed by the second ones. -/
theorem flattenPairs_perm_fst_snd (ps : List (ℕ × ℕ)) :
    (flattenPairs ps).Perm (ps.map Prod.fst ++ ps.map Prod.snd) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [flattenPairs_cons, List.map_cons, List.cons_append]
    refine List.Perm.cons a ?_
    exact (List.Perm.cons b ih).trans List.perm_middle.symm

/-- Membership in the flattened pairs of both sides. -/
theorem mem_flattenPairs_append {x : ℕ} {lhs rhs : List (ℕ × ℕ)} :
    x ∈ flattenPairs (lhs ++ rhs) ↔
      (∃ p ∈ lhs, x = p.1 ∨ x = p.2) ∨ (∃ p ∈ rhs, x = p.1 ∨ x = p.2) := by
  rw [flattenPairs_append, List.mem_append, mem_flattenPairs, mem_flattenPairs]

/-- **Specification-level criterion, counting version.** `lhs` and `rhs` have at most `n` pairs in
total and every `x ∈ [1, 2n]` is a base or an exponent of some pair. -/
theorem valid_of_cover {n : ℕ} {lhs rhs : List (ℕ × ℕ)} (hlen : lhs.length + rhs.length ≤ n)
    (hcov : ∀ x, 1 ≤ x → x ≤ 2 * n → x ∈ flattenPairs (lhs ++ rhs)) :
    isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true :=
  isPermOfRange_of_cover (by simp; omega) hcov

/-- **Specification-level criterion, bases/exponents version.** Bases and exponents of all pairs
together are a permutation of a list `cells` that passes the check. -/
theorem valid_of_bases_exps {n : ℕ} {lhs rhs : List (ℕ × ℕ)} {cells : List ℕ}
    (hperm : ((lhs ++ rhs).map Prod.fst ++ (lhs ++ rhs).map Prod.snd).Perm cells)
    (hcells : isPermOfRange cells (2 * n) = true) :
    isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true :=
  isPermOfRange_of_perm ((flattenPairs_perm_fst_snd _).trans hperm) hcells

/-! ## Part 2: pieces -/

/-- A piece of a cover: a list of cells without repetition and a predicate describing exactly
which numbers occur. Keep `P` a plain arithmetic statement (interval + congruence with literal
modulus) so that `omega` can decide disjointness and coverage. -/
structure Piece where
  /-- the cells, in the order in which the construction lists them -/
  cells : List ℕ
  /-- the membership predicate -/
  P : ℕ → Prop
  mem : ∀ x, x ∈ cells ↔ P x
  nodup : cells.Nodup

namespace Piece

/-- Pairwise disjointness of the predicates of a list of pieces, as plain `∀`-statements. -/
def PairwiseDisjoint (ps : List Piece) : Prop :=
  ps.Pairwise (fun p q => ∀ x, p.P x → q.P x → False)

/-- All cells of a list of pieces. -/
def allCells (ps : List Piece) : List ℕ := ps.flatMap Piece.cells

theorem mem_allCells {ps : List Piece} {x : ℕ} : x ∈ allCells ps ↔ ∃ p ∈ ps, p.P x := by
  simp only [allCells, List.mem_flatMap]
  exact ⟨fun ⟨p, hp, hx⟩ => ⟨p, hp, (p.mem x).mp hx⟩, fun ⟨p, hp, hx⟩ => ⟨p, hp, (p.mem x).mpr hx⟩⟩

theorem nodup_allCells {ps : List Piece} (hd : PairwiseDisjoint ps) : (allCells ps).Nodup := by
  unfold allCells
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => p.nodup, hd.imp ?_⟩
  intro p q hpq
  simp only [Function.onFun, List.disjoint_left]
  intro x hxp hxq
  exact hpq x ((p.mem x).mp hxp) ((q.mem x).mp hxq)

/-- The empty piece. -/
def empty : Piece := ⟨[], fun _ => False, by simp, List.nodup_nil⟩

/-- The union of two disjoint pieces is a piece (cells concatenated, predicates joined by `∨`). -/
def union (p q : Piece) (h : ∀ x, p.P x → q.P x → False) : Piece where
  cells := p.cells ++ q.cells
  P := fun x => p.P x ∨ q.P x
  mem := fun x => by rw [List.mem_append, p.mem, q.mem]
  nodup := List.Nodup.append p.nodup q.nodup
    (fun x hxp hxq => h x ((p.mem x).mp hxp) ((q.mem x).mp hxq))

/-- A piece with its predicate replaced by an equivalent one (e.g. an `omega`-friendly form). -/
def congr (p : Piece) (Q : ℕ → Prop) (h : ∀ x, p.P x ↔ Q x) : Piece :=
  ⟨p.cells, Q, fun x => (p.mem x).trans (h x), p.nodup⟩

/-- A piece with its cells reordered. -/
def reorder (p : Piece) (l : List ℕ) (h : l.Perm p.cells) : Piece :=
  ⟨l, p.P, fun x => (h.mem_iff).trans (p.mem x), h.nodup_iff.mpr p.nodup⟩

/-- A piece from any nodup list (predicate: membership). -/
def ofList (l : List ℕ) (h : l.Nodup) : Piece := ⟨l, fun x => x ∈ l, fun _ => Iff.rfl, h⟩

end Piece

open Piece in
/-- **Pieces ⇒ permutation of a target.** Pairwise disjoint pieces whose predicates cover
exactly the members of a nodup `target`: the concatenation of the cells is a permutation of
`target`. -/
theorem perm_of_pieces {ps : List Piece} {target : List ℕ} (ht : target.Nodup)
    (hd : PairwiseDisjoint ps) (hcov : ∀ x, x ∈ target ↔ ∃ p ∈ ps, p.P x) :
    (allCells ps).Perm target :=
  perm_of_nodup_mem (nodup_allCells hd) ht (fun x => mem_allCells.trans (hcov x).symm)

open Piece in
/-- **Pieces ⇒ `isPermOfRange`.** Pairwise disjoint pieces whose predicates cover exactly
`1, …, m`. -/
theorem isPermOfRange_of_pieces {ps : List Piece} {m : ℕ} (hd : PairwiseDisjoint ps)
    (hcov : ∀ x, (1 ≤ x ∧ x ≤ m) ↔ ∃ p ∈ ps, p.P x) :
    isPermOfRange (allCells ps) m = true :=
  isPermOfRange_of_nodup_mem (nodup_allCells hd) (fun x => mem_allCells.trans (hcov x).symm)

open Piece in
/-- **Pieces ⇒ `Solution.valid`.** The flattened pairs are, up to order, the cells of pairwise
disjoint pieces covering exactly `1, …, 2n`. -/
theorem valid_of_pieces {n : ℕ} {lhs rhs : List (ℕ × ℕ)} {ps : List Piece}
    (hperm : (flattenPairs (lhs ++ rhs)).Perm (allCells ps)) (hd : PairwiseDisjoint ps)
    (hcov : ∀ x, (1 ≤ x ∧ x ≤ 2 * n) ↔ ∃ p ∈ ps, p.P x) :
    isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true :=
  isPermOfRange_of_perm hperm (isPermOfRange_of_pieces hd hcov)

/-- **Obligation O2** of `research/binary_final/Obligations.lean` (statement copied verbatim from
`PowerProducts.BinaryObligations.O2_exactCover`). -/
theorem O2_exactCover_proof :
    ∀ (pieces : List (List ℕ × (ℕ → Bool))) (target : List ℕ), target.Nodup →
      (∀ q ∈ pieces, q.1.Nodup ∧ ∀ x, x ∈ q.1 ↔ q.2 x = true) →
      pieces.Pairwise (fun a b => ∀ x, ¬ (a.2 x = true ∧ b.2 x = true)) →
      (∀ x, x ∈ target ↔ ∃ q ∈ pieces, q.2 x = true) →
      (pieces.flatMap Prod.fst).Perm target := by
  intro pieces target ht hq hd hcov
  refine perm_of_nodup_mem ?_ ht (fun x => ?_)
  · rw [List.nodup_flatMap]
    refine ⟨fun q hqm => (hq q hqm).1, ?_⟩
    refine (List.Pairwise.and_mem.mp hd).imp ?_
    rintro a b ⟨ha, hb, hab⟩
    simp only [Function.onFun, List.disjoint_left]
    intro x hxa hxb
    exact hab x ⟨((hq a ha).2 x).mp hxa, ((hq b hb).2 x).mp hxb⟩
  · rw [hcov, List.mem_flatMap]
    exact ⟨fun ⟨q, hqm, hx⟩ => ⟨q, hqm, ((hq q hqm).2 x).mp hx⟩,
      fun ⟨q, hqm, hx⟩ => ⟨q, hqm, ((hq q hqm).2 x).mpr hx⟩⟩

end PowerProducts.Cover


/-! ## Part 3a: binary columns (generic) -/

namespace PowerProducts.Cover

/-- Unique binary decomposition: `k·2^i = k'·2^i'` with `k`, `k'` odd forces `k = k'`, `i = i'`. -/
theorem odd_mul_two_pow_inj {k k' : ℕ} (hk : k % 2 = 1) (hk' : k' % 2 = 1) :
    ∀ {i i' : ℕ}, k * 2 ^ i = k' * 2 ^ i' → k = k' ∧ i = i'
  | 0, 0, h => by simpa using h
  | 0, i' + 1, h => by simp only [pow_succ, pow_zero, mul_one, ← mul_assoc] at h; omega
  | i + 1, 0, h => by simp only [pow_succ, pow_zero, mul_one, ← mul_assoc] at h; omega
  | i + 1, i' + 1, h => by
      simp only [pow_succ, ← mul_assoc] at h
      have := odd_mul_two_pow_inj hk hk' (i := i) (i' := i') (by omega)
      omega

/-- Every positive number is `k·2^i` with `k` odd. -/
theorem exists_odd_mul_two_pow : ∀ x : ℕ, 1 ≤ x → ∃ k i, k % 2 = 1 ∧ x = k * 2 ^ i := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · obtain ⟨k, i, hk, hki⟩ := ih (x / 2) (by omega) (by omega)
      exact ⟨k, i + 1, hk, by rw [pow_succ, ← mul_assoc]; omega⟩
    · exact ⟨x, 0, h, by simp⟩

/-- For `x = k·2^i ≤ N` with `k` odd: `4k ≤ N` is a linear condition on `x`. -/
theorem four_mul_odd_le_iff {k i N x : ℕ} (hk : k % 2 = 1) (hx : x = k * 2 ^ i) (hN : x ≤ N) :
    4 * k ≤ N ↔ (x % 2 = 1 → 4 * x ≤ N) ∧ (x % 4 = 2 → 2 * x ≤ N) := by
  rcases i with _ | _ | i
  · simp at hx; subst hx; omega
  · simp at hx; omega
  · have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle : k ≤ k * 2 ^ i := Nat.le_mul_of_pos_right k hpos
    have hx' : x = 4 * (k * 2 ^ i) := by rw [hx]; ring
    generalize k * 2 ^ i = y at hx' hle
    omega

/-- The cells of the columns `k ∈ ks`: column `k` consists of `k, 2k, …, k·2^(L k − 1)`. -/
def columnCells (ks : List ℕ) (L : ℕ → ℕ) : List ℕ :=
  ks.flatMap (fun k => (List.range (L k)).map (fun i => k * 2 ^ i))

theorem mem_columnCells {ks : List ℕ} {L : ℕ → ℕ} {x : ℕ} :
    x ∈ columnCells ks L ↔ ∃ k ∈ ks, ∃ i < L k, x = k * 2 ^ i := by
  simp only [columnCells, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩; exact ⟨k, hk, i, hi, rfl⟩
  · rintro ⟨k, hk, i, hi, rfl⟩; exact ⟨k, hk, i, hi, rfl⟩

theorem nodup_columnCells {ks : List ℕ} {L : ℕ → ℕ} (hks : ks.Nodup)
    (hodd : ∀ k ∈ ks, k % 2 = 1) : (columnCells ks L).Nodup := by
  unfold columnCells
  rw [List.nodup_flatMap]
  constructor
  · intro k hk
    refine List.Nodup.map ?_ List.nodup_range
    intro i i' h
    exact (odd_mul_two_pow_inj (hodd k hk) (hodd k hk) h).2
  · refine (List.Pairwise.and_mem.mp hks).imp ?_
    rintro k k' ⟨hk, hk', hne⟩
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro x ⟨i, _, rfl⟩ ⟨i', _, h⟩
    exact hne (odd_mul_two_pow_inj (hodd k hk) (hodd k' hk') h.symm).1

theorem length_columnCells (ks : List ℕ) (L : ℕ → ℕ) :
    (columnCells ks L).length = (ks.map L).sum := by
  simp [columnCells, List.length_flatMap]

/-- **Column piece.** The columns of the odd numbers `k ∈ ks` with `L k` cells each. -/
def Piece.columns (ks : List ℕ) (L : ℕ → ℕ) (hks : ks.Nodup) (hodd : ∀ k ∈ ks, k % 2 = 1) :
    Piece :=
  ⟨columnCells ks L, fun x => ∃ k ∈ ks, ∃ i < L k, x = k * 2 ^ i, fun _ => mem_columnCells,
    nodup_columnCells hks hodd⟩

/-- **Single binary column** `k, 2k, …, k·2^(L−1)` (`k` odd). -/
def Piece.column (k L : ℕ) (hk : k % 2 = 1) : Piece :=
  (Piece.columns [k] (fun _ => L) (List.nodup_singleton k) (by simpa using hk)).congr
    (fun x => ∃ i < L, x = k * 2 ^ i) (fun x => by simp [Piece.columns])

end PowerProducts.Cover

/-! ## Defs of `research/binary_final/Obligations.lean` (frozen interface v2, commit a6b1c0e,
copied verbatim)

When pasting this file after `Obligations.lean`, delete this section. -/

namespace PowerProducts.BinaryObligations

open PowerProducts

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

/-- **O1** (pure arithmetic). The cells `k·2^i` (`k ∈ colKeys n`, `i < colLen n k`) and the
powers `2^i` (`i < colLen n 1`) enumerate exactly the `x ∈ [1, 2n]` with `4·oddPart x ≤ 2n`. -/
def O1_baseEnum : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((colKeys n).flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i)) ++
      (List.range (colLen n 1)).map (fun i => 2 ^ i)).Perm
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)))

end PowerProducts.BinaryObligations

/-! ## Part O1: the base enumeration -/

namespace PowerProducts.Cover

open PowerProducts.BinaryObligations

theorem oddPart_of_odd {k : ℕ} (hk : k % 2 = 1) : oddPart k = k := by
  rw [oddPart]
  split_ifs with h
  · omega
  · rfl

theorem oddPart_two_mul {x : ℕ} (hx : x ≠ 0) : oddPart (2 * x) = oddPart x := by
  rw [oddPart]
  split_ifs with h
  · congr 1
    omega
  · omega

/-- `oddPart (k·2^i) = k` for odd `k`. -/
theorem oddPart_mul_two_pow {k : ℕ} (hk : k % 2 = 1) (i : ℕ) : oddPart (k * 2 ^ i) = k := by
  induction i with
  | zero => simpa using oddPart_of_odd hk
  | succ i ih =>
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle : k ≤ k * 2 ^ i := Nat.le_mul_of_pos_right k hpos
    rw [pow_succ, show k * (2 ^ i * 2) = 2 * (k * 2 ^ i) by ring, oddPart_two_mul (by omega), ih]

/-- `x = oddPart x · 2^i` with `oddPart x` odd, for `x ≥ 1`. -/
theorem oddPart_spec {x : ℕ} (hx : 1 ≤ x) : oddPart x % 2 = 1 ∧ ∃ i, x = oddPart x * 2 ^ i := by
  obtain ⟨k, i, hk, rfl⟩ := exists_odd_mul_two_pow x hx
  rw [oddPart_mul_two_pow hk]
  exact ⟨hk, i, rfl⟩

/-- **Linear form of the base condition** (valid for every `x ≤ N`, including `x = 0`). -/
theorem four_oddPart_le_iff {N x : ℕ} (hN : x ≤ N) :
    4 * oddPart x ≤ N ↔ (x % 2 = 1 → 4 * x ≤ N) ∧ (x % 4 = 2 → 2 * x ≤ N) := by
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · subst h0
    have : oddPart 0 = 0 := by rw [oddPart]; simp
    simp [this]
  · obtain ⟨hodd, i, hi⟩ := oddPart_spec hpos
    exact four_mul_odd_le_iff hodd hi hN

theorem mem_colKeys {n k : ℕ} : k ∈ colKeys n ↔ k % 2 = 1 ∧ 3 ≤ k ∧ 4 * k ≤ 2 * n := by
  simp only [colKeys, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  omega

theorem nodup_colKeys (n : ℕ) : (colKeys n).Nodup := List.Nodup.filter _ List.nodup_range

/-- `i < colLen n k ↔ k·2^i ≤ 2n` for `1 ≤ k ≤ 2n`. -/
theorem lt_colLen {n k i : ℕ} (hk : 1 ≤ k) (hkn : k ≤ 2 * n) :
    i < colLen n k ↔ k * 2 ^ i ≤ 2 * n := by
  have hne : 2 * n / k ≠ 0 := by
    have := (Nat.le_div_iff_mul_le hk).mpr (show 1 * k ≤ 2 * n by omega)
    omega
  unfold colLen
  rw [Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) hne, Nat.le_div_iff_mul_le hk,
    Nat.mul_comm]

/-- The base enumeration is the column piece over `colKeys n ++ [1]`. -/
theorem baseEnum_eq (n : ℕ) :
    (colKeys n).flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i)) ++
      (List.range (colLen n 1)).map (fun i => 2 ^ i) =
    columnCells (colKeys n ++ [1]) (colLen n) := by
  simp [columnCells]

/-- **Obligation O1** of `research/binary_final/Obligations.lean`. -/
theorem O1_baseEnum_proof : O1_baseEnum := by
  intro n hn
  rw [baseEnum_eq]
  have hks : (colKeys n ++ [1]).Nodup := by
    refine List.Nodup.append (nodup_colKeys n) (List.nodup_singleton 1) ?_
    intro k hk h1
    rw [List.mem_singleton] at h1
    rw [mem_colKeys] at hk
    omega
  have hodd : ∀ k ∈ colKeys n ++ [1], k % 2 = 1 := by
    intro k hk
    rw [List.mem_append, List.mem_singleton, mem_colKeys] at hk
    omega
  refine perm_of_nodup_mem (nodup_columnCells hks hodd) (List.Nodup.filter _ List.nodup_range') (fun x => ?_)
  rw [mem_columnCells, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩
    have hk1 := hodd k hk
    rw [List.mem_append, List.mem_singleton, mem_colKeys] at hk
    rw [lt_colLen (by omega) (by omega)] at hi
    rw [oddPart_mul_two_pow hk1]
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle : k ≤ k * 2 ^ i := Nat.le_mul_of_pos_right k hpos
    omega
  · rintro ⟨⟨hx1, hx2⟩, hb⟩
    obtain ⟨hodd', i, hi⟩ := oddPart_spec hx1
    refine ⟨oddPart x, ?_, i, ?_, hi⟩
    · rw [List.mem_append, List.mem_singleton, mem_colKeys]
      omega
    · rw [lt_colLen (by omega) (by omega), ← hi]
      omega

/-! ## Part E: the exponent list in linear form -/

/-- **Linear form of `isBase`** for `x ≤ 2n`. -/
theorem isBase_iff {n j x : ℕ} (hx : x ≤ 2 * n) : isBase n j x = true ↔
    (((x % 2 = 1 → 2 * x ≤ n) ∧ (x % 4 = 2 → x ≤ n)) ∧ ¬ (n % 4 = 2 ∧ x = 1)) ∨
      (n % 4 = 1 ∧ x = j * j) := by
  simp [isBase, four_oddPart_le_iff hx]
  omega

/-- **Linear form of the exponent list.** `x` is an exponent iff `1 ≤ x ≤ 2n` and
(`x` odd with `2x > n`, or `x ≡ 2 (mod 4)` with `x > n`, or `x = 1` when `n ≡ 2 (mod 4)`), and
`x` is not the extra base `j·j` when `n ≡ 1 (mod 4)` (interface v2). All conditions are
`omega`-decidable (`j * j` is an atom for `omega`). -/
theorem mem_expList {n j x : ℕ} : x ∈ expList n j ↔
    1 ≤ x ∧ x ≤ 2 * n ∧
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) ∧
      ¬ (n % 4 = 1 ∧ x = j * j) := by
  unfold expList
  rw [List.mem_filter, List.mem_range'_1, Bool.not_eq_true', ← Bool.not_eq_true]
  by_cases hx : x ≤ 2 * n
  · rw [isBase_iff hx]
    omega
  · constructor
    · rintro ⟨⟨_, _⟩, _⟩; omega
    · rintro ⟨_, _, _⟩; omega

theorem nodup_expList (n j : ℕ) : (expList n j).Nodup := List.Nodup.filter _ List.nodup_range'

open Piece in
/-- **Pieces ⇒ the `cover` field of `LayoutOK`** (up to the order of the cells): pairwise disjoint
pieces whose predicates cover exactly the exponents, in linear form. -/
theorem perm_expList_of_pieces {n j : ℕ} {ps : List Piece} (hd : PairwiseDisjoint ps)
    (hcov : ∀ x, (1 ≤ x ∧ x ≤ 2 * n ∧
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) ∧
      ¬ (n % 4 = 1 ∧ x = j * j)) ↔ ∃ p ∈ ps, p.P x) :
    (allCells ps).Perm (expList n j) :=
  perm_of_pieces (nodup_expList n j) hd (fun x => mem_expList.trans (hcov x))

/-! ## Part 3b: arithmetic progressions, intervals, families -/

/-- The cells `a, a + d, …, a + d(m − 1)`. -/
def apCells (a d m : ℕ) : List ℕ := (List.range m).map (fun i => a + d * i)

@[simp] theorem length_apCells (a d m : ℕ) : (apCells a d m).length = m := by simp [apCells]

/-- **Closed-form membership in an arithmetic progression** (`d ≥ 1`). -/
theorem mem_apCells {a d m x : ℕ} (hd : 0 < d) :
    x ∈ apCells a d m ↔ a ≤ x ∧ x < a + d * m ∧ x % d = a % d := by
  simp only [apCells, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Nat.le_add_right _ _, ?_, Nat.add_mul_mod_self_left _ _ _⟩
    have := Nat.mul_lt_mul_of_pos_left hi hd
    omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' h1).mp h3.symm
    refine ⟨i, ?_, by omega⟩
    have : d * i < d * m := by omega
    exact Nat.lt_of_mul_lt_mul_left this

theorem nodup_apCells {a d m : ℕ} (hd : 0 < d) : (apCells a d m).Nodup := by
  refine List.Nodup.map ?_ List.nodup_range
  intro i i' h
  have : d * i = d * i' := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left hd this

/-- **Arithmetic-progression piece** `{a + d·i : i < m}`; membership: `a ≤ x < a + d·m` and
`x ≡ a (mod d)`. With a literal `d` the predicate is `omega`-decidable. -/
def Piece.ap (a d m : ℕ) (hd : 0 < d) : Piece :=
  ⟨apCells a d m, fun x => a ≤ x ∧ x < a + d * m ∧ x % d = a % d, fun _ => mem_apCells hd,
    nodup_apCells hd⟩

@[simp] theorem Piece.ap_cells (a d m : ℕ) (hd : 0 < d) :
    (Piece.ap a d m hd).cells = (List.range m).map (fun i => a + d * i) := rfl

@[simp] theorem Piece.ap_P (a d m : ℕ) (hd : 0 < d) (x : ℕ) :
    (Piece.ap a d m hd).P x ↔ a ≤ x ∧ x < a + d * m ∧ x % d = a % d := Iff.rfl

/-- **Interval piece** `{a, a + 1, …, a + m − 1}` (cells `List.range' a m`). -/
def Piece.interval (a m : ℕ) : Piece :=
  ⟨List.range' a m, fun x => a ≤ x ∧ x < a + m, fun _ => List.mem_range'_1, List.nodup_range'⟩

@[simp] theorem Piece.interval_cells (a m : ℕ) : (Piece.interval a m).cells = List.range' a m := rfl

@[simp] theorem Piece.interval_P (a m x : ℕ) : (Piece.interval a m).P x ↔ a ≤ x ∧ x < a + m :=
  Iff.rfl

/-- The cells of a family: step `j < J` contributes the list `f j`. -/
def familyCells (J : ℕ) (f : ℕ → List ℕ) : List ℕ := (List.range J).flatMap f

theorem mem_familyCells {J : ℕ} {f : ℕ → List ℕ} {x : ℕ} :
    x ∈ familyCells J f ↔ ∃ j < J, x ∈ f j := by
  simp [familyCells]

/-- A family is nodup if every step is and a *decoding function* recovers the step from a cell. -/
theorem nodup_familyCells {J : ℕ} {f : ℕ → List ℕ} (dec : ℕ → ℕ)
    (hnd : ∀ j < J, (f j).Nodup) (hdec : ∀ j < J, ∀ x ∈ f j, dec x = j) :
    (familyCells J f).Nodup := by
  unfold familyCells
  rw [List.nodup_flatMap]
  refine ⟨fun j hj => hnd j (List.mem_range.mp hj), ?_⟩
  refine (List.Pairwise.and_mem.mp List.nodup_range).imp ?_
  rintro j j' ⟨hj, hj', hne⟩
  simp only [Function.onFun, List.disjoint_left]
  intro x hx hx'
  exact hne ((hdec j (List.mem_range.mp hj) x hx).symm.trans (hdec j' (List.mem_range.mp hj') x hx'))

theorem length_familyCells {J r : ℕ} {f : ℕ → List ℕ} (h : ∀ j < J, (f j).length = r) :
    (familyCells J f).length = J * r := by
  unfold familyCells
  induction J with
  | zero => simp
  | succ J ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    simp [h J (Nat.lt_succ_self J), Nat.succ_mul]

/-- **Family piece with a decoder.** Step `j < J` contributes the explicit list `f j`
(e.g. `[x₀ + 8j, x₀ + 8j + 2]`); `dec` recovers `j` from a cell (e.g. `(x − x₀) / 8`); `P` is the
closed-form membership predicate. With affine `f` and literal moduli the three side conditions
are closed by `simp only [List.mem_cons, …]` and `omega` (see `family_example`). -/
def Piece.family (J : ℕ) (f : ℕ → List ℕ) (dec : ℕ → ℕ) (P : ℕ → Prop)
    (hnd : ∀ j < J, (f j).Nodup)
    (hfwd : ∀ j < J, ∀ x ∈ f j, dec x = j ∧ P x)
    (hbwd : ∀ x, P x → dec x < J ∧ x ∈ f (dec x)) : Piece :=
  ⟨familyCells J f, P,
    fun x => mem_familyCells.trans
      ⟨fun ⟨j, hj, hx⟩ => (hfwd j hj x hx).2, fun hx => ⟨dec x, (hbwd x hx).1, (hbwd x hx).2⟩⟩,
    nodup_familyCells dec hnd (fun j hj x hx => (hfwd j hj x hx).1)⟩

@[simp] theorem Piece.family_cells (J : ℕ) (f : ℕ → List ℕ) (dec : ℕ → ℕ) (P : ℕ → Prop)
    (hnd hfwd hbwd) : (Piece.family J f dec P hnd hfwd hbwd).cells = (List.range J).flatMap f :=
  rfl

@[simp] theorem Piece.family_P (J : ℕ) (f : ℕ → List ℕ) (dec : ℕ → ℕ) (P : ℕ → Prop)
    (hnd hfwd hbwd) (x : ℕ) : (Piece.family J f dec P hnd hfwd hbwd).P x ↔ P x := Iff.rfl

/-- A family whose steps are `[f₁ j, f₂ j, …]` is, up to order, the first function's values
followed by the family of the remaining ones. Peel repeatedly to reduce an affine family with
different slopes (e.g. `[a + 2j, 2a + 4j, 3a + 6j]`) to arithmetic progressions. -/
theorem familyCells_cons_perm (J : ℕ) (f : ℕ → ℕ) (g : ℕ → List ℕ) :
    (familyCells J (fun j => f j :: g j)).Perm ((List.range J).map f ++ familyCells J g) := by
  unfold familyCells
  have h := List.flatMap_append_perm (List.range J) (fun j => [f j]) g
  have h1 : (List.range J).flatMap (fun j => [f j]) = (List.range J).map f := by
    induction (List.range J) with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]
  rw [h1] at h
  exact h.symm

theorem familyCells_nil (J : ℕ) : familyCells J (fun _ => []) = [] := by
  simp [familyCells]

/-- Two interleaved affine functions: `[f j, g j]` for `j < J` is the two progressions. -/
theorem familyCells_pair_perm (J a d b e : ℕ) :
    (familyCells J (fun j => [a + d * j, b + e * j])).Perm (apCells a d J ++ apCells b e J) := by
  refine (familyCells_cons_perm J _ _).trans (List.Perm.append_left _ ?_)
  refine (familyCells_cons_perm J _ _).trans ?_
  rw [familyCells_nil, List.append_nil]
  rfl

/-- Three interleaved affine functions. -/
theorem familyCells_triple_perm (J a d b e c g : ℕ) :
    (familyCells J (fun j => [a + d * j, b + e * j, c + g * j])).Perm
      (apCells a d J ++ (apCells b e J ++ apCells c g J)) := by
  refine (familyCells_cons_perm J _ _).trans (List.Perm.append_left _ ?_)
  refine (familyCells_cons_perm J _ _).trans (List.Perm.append_left _ ?_)
  refine (familyCells_cons_perm J _ _).trans ?_
  rw [familyCells_nil, List.append_nil]
  rfl

/-! ### The `pieces_omega` tactic

Closes the side conditions `Piece.PairwiseDisjoint [p₁, …, p_r]` and
`∀ x, target x ↔ ∃ p ∈ [p₁, …, p_r], p.P x` when every `pᵢ.P` unfolds (by the `@[simp]` lemmas
`Piece.ap_P`, `Piece.interval_P`, `Piece.family_P` and the extra lemmas passed in brackets) to
linear arithmetic with literal moduli. -/

/-- `pieces_omega` or `pieces_omega [lemmas]`: unfold a literal list of pieces and call `omega`. -/
syntax "pieces_omega" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| pieces_omega) => `(tactic| pieces_omega [])
  | `(tactic| pieces_omega [$ls,*]) => `(tactic| (
      simp only [Piece.PairwiseDisjoint, List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
        List.not_mem_nil, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left,
        or_false, and_true, false_imp_iff, implies_true, exists_false, false_and,
        Piece.ap_P, Piece.interval_P, Piece.family_P, $ls,*]
      repeat' apply And.intro
      all_goals (intros; omega)))

/-! ## Part 4: worked examples -/

/-- **Toy cover.** For every `n`, the numbers `1..2n` are the odd numbers, the numbers
`≡ 2 (mod 4)` and the multiples of 4: three progressions, two one-line side conditions. -/
theorem toy_cover (n : ℕ) :
    isPermOfRange
      (Piece.allCells [Piece.ap 1 2 n (by norm_num), Piece.ap 2 4 ((n + 1) / 2) (by norm_num),
        Piece.ap 4 4 (n / 2) (by norm_num)]) (2 * n) = true := by
  apply isPermOfRange_of_pieces
  · pieces_omega
  · pieces_omega

/-- The same cover through the counting criterion: no disjointness, only a length identity. -/
theorem toy_cover_counting (n : ℕ) :
    isPermOfRange (apCells 1 2 n ++ apCells 2 4 ((n + 1) / 2) ++ apCells 4 4 (n / 2)) (2 * n)
      = true := by
  apply isPermOfRange_of_cover
  · simp only [List.length_append, length_apCells]; omega
  · intro x h1 h2
    simp only [List.mem_append, mem_apCells (show 0 < 2 by norm_num),
      mem_apCells (show 0 < 4 by norm_num)]
    omega

/-- **Family with a decoder.** Blocks `{x₀ + 8j, x₀ + 8j + 2, x₀ + 8j + 4, x₀ + 8j + 6}` for
`j < J` are the numbers `≡ x₀ (mod 2)` of `[x₀, x₀ + 8J)`; the decoder is `(x − x₀) / 8`. -/
def family_example (x₀ J : ℕ) : Piece :=
  Piece.family J (fun j => [x₀ + 8 * j, x₀ + 8 * j + 2, x₀ + 8 * j + 4, x₀ + 8 * j + 6])
    (fun x => (x - x₀) / 8) (fun x => x₀ ≤ x ∧ x < x₀ + 8 * J ∧ x % 2 = x₀ % 2)
    (fun j _ => by simp)
    (fun j hj x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)

/-- **Affine family with three slopes.** The triples `{a + 2j, 2a + 4j, 3a + 6j}`, `j < J`
(`a` odd, `J ≤ a` so that `3a ≥ a + 2J`), i.e. `{u, 2u, 3u}` for the odd `u ∈ [a, a + 2J)`, as
a piece: reorder the union of three progressions. -/
def triple_example (a J : ℕ) (ha : a % 2 = 1) (hJ : J ≤ a) : Piece :=
  (((Piece.ap a 2 J (by norm_num)).union
      ((Piece.ap (2 * a) 4 J (by norm_num)).union (Piece.ap (3 * a) 6 J (by norm_num))
        (by simp only [Piece.ap_P]; omega))
      (by simp only [Piece.union, Piece.ap_P]; omega)).reorder
    (familyCells J (fun j => [a + 2 * j, 2 * a + 4 * j, 3 * a + 6 * j]))
    (familyCells_triple_perm J a 2 (2 * a) 4 (3 * a) 6))

/-! ## Part C: counting. `(expList n j).length = n` and the surjective form of `cover` -/

theorem length_filter_add_filter_not (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp only [List.filter_cons, h, Bool.not_true, ite_true, List.length_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have h' : p a = false := by simpa using h
      simp only [List.filter_cons, h', Bool.not_false, ite_true, List.length_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- **Base count (R1), general form.** A nodup list whose members are the binary bases in linear
form, without `1` when `s = 1` and with one extra odd number `q > n/2` when `t = 1`, has
`⌈(n/2)/2⌉ − s + ⌊(n+2)/4⌋ + ⌊n/2⌋ + t` elements: three arithmetic progressions and a point. -/
theorem length_of_baseLin {n s t q : ℕ} {l : List ℕ} (hl : l.Nodup) (hn : 2 ≤ n) (hs : s ≤ 1)
    (ht : t ≤ 1) (hq : t = 1 → q % 2 = 1 ∧ n < 2 * q ∧ q ≤ 2 * n)
    (hmem : ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ 2 * n ∧
      ((((x % 2 = 1 → 2 * x ≤ n) ∧ (x % 4 = 2 → x ≤ n)) ∧ ¬ (s = 1 ∧ x = 1)) ∨
        (t = 1 ∧ x = q))) :
    l.length = (n / 2 + 1) / 2 - s + (n + 2) / 4 + n / 2 + t := by
  have hp := perm_of_pieces
    (ps := [Piece.ap (1 + 2 * s) 2 ((n / 2 + 1) / 2 - s) (by norm_num),
      Piece.ap 2 4 ((n + 2) / 4) (by norm_num), Piece.ap 4 4 (n / 2) (by norm_num),
      Piece.ap q 1 t (by norm_num)]) hl (by pieces_omega)
    (by intro x; rw [hmem]; pieces_omega)
  rw [← hp.length_eq]
  simp [Piece.allCells]
  omega

/-- **R1 in Lean.** The plain binary bases `{x ∈ [1, 2n] : 4·oddPart x ≤ 2n}` number
`n + δ`, `δ = 0, −1, +1, 0` for `n ≡ 0, 1, 2, 3 (mod 4)`. -/
theorem length_baseList {n : ℕ} (hn : 2 ≤ n) :
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n))).length =
      (n / 2 + 1) / 2 + (n + 2) / 4 + n / 2 := by
  have h := length_of_baseLin (n := n) (s := 0) (t := 0) (q := 0)
    (l := (List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)))
    (List.Nodup.filter _ List.nodup_range') hn (by norm_num) (by norm_num) (by norm_num)
    (fun x => by
      rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
      by_cases hx : x ≤ 2 * n
      · rw [four_oddPart_le_iff hx]; omega
      · constructor
        · rintro ⟨⟨_, _⟩, _⟩; omega
        · rintro ⟨_, _, _⟩; omega)
  omega

/-- **The exponent list has exactly `n` elements**, provided that for `n ≡ 1 (mod 4)` the extra
base `j·j` is an odd number of `(n/2, 2n]` (which the `ghost` field of `LayoutOK` gives). -/
theorem length_expList {n j : ℕ} (hn : 2 ≤ n)
    (hj : n % 4 = 1 → (j * j) % 2 = 1 ∧ n < 2 * (j * j) ∧ j * j ≤ 2 * n) :
    (expList n j).length = n := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, (n % 4 = 2 → s = 1) ∧ (¬ n % 4 = 2 → s = 0) := by
    by_cases h : n % 4 = 2
    · exact ⟨1, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨0, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, (n % 4 = 1 → t = 1) ∧ (¬ n % 4 = 1 → t = 0) := by
    by_cases h : n % 4 = 1
    · exact ⟨1, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨0, fun h' => absurd h' h, fun _ => rfl⟩
  have hb := length_of_baseLin (n := n) (s := s) (t := t) (q := j * j)
    (l := (List.range' 1 (2 * n)).filter (fun x => isBase n j x))
    (List.Nodup.filter _ List.nodup_range') hn (by omega) (by omega) (by omega)
    (fun x => by
      rw [List.mem_filter, List.mem_range'_1]
      by_cases hx : x ≤ 2 * n
      · rw [isBase_iff hx]; omega
      · constructor
        · rintro ⟨⟨_, _⟩, _⟩; omega
        · rintro ⟨_, _, _⟩; omega)
  have hsum := length_filter_add_filter_not (fun x => isBase n j x) (List.range' 1 (2 * n))
  rw [List.length_range'] at hsum
  unfold expList
  omega

theorem sum_map_ite_eq (l : List ℕ) (j : ℕ) :
    (l.map (fun k => if k = j then 1 else 0)).sum = l.count j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = j
    · subst h; simp [ih]; omega
    · simp [h, ih]

/-- Total length of the columns: `Σ_{k ∈ colKeys n} colLen n k + colLen n 1` is the number of
plain bases (by O1). -/
theorem sum_colLen {n : ℕ} (hn : 2 ≤ n) :
    ((colKeys n).map (colLen n)).sum + colLen n 1 = (n / 2 + 1) / 2 + (n + 2) / 4 + n / 2 := by
  have h := (O1_baseEnum_proof n hn).length_eq
  rw [length_baseList hn] at h
  rw [← h]
  simp [List.length_flatMap]

/-- **The layout uses exactly `n` exponents** (from the `len` and `ghost` fields alone). -/
theorem length_layoutExps {n : ℕ} {L : Layout} (hn : 2 ≤ n)
    (len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
      start1 n + L.junk.length = colLen n 1)
    (ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ 2 * n < 4 * (L.j * L.j) ∧ L.j * L.j ≤ 2 * n) :
    (layoutExps n L).length = n := by
  obtain ⟨len1, len2⟩ := len
  have hcols : ((colKeys n).map (fun k => (((L.groups k).flatMap id).map Prod.fst).length)).sum +
      ((colKeys n).map (colStart n L)).sum = ((colKeys n).map (colLen n)).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hg : (((L.groups k).flatMap id).map Prod.fst).length =
        ((L.groups k).map List.length).sum := by
      rw [List.length_map, List.length_flatMap]
      rfl
    rw [← len1 k hk, hg, Nat.add_comm]
  have hstart : ((colKeys n).map (colStart n L)).sum = if n % 4 = 1 then 1 else 0 := by
    by_cases h1 : n % 4 = 1
    · have : (colKeys n).map (colStart n L) = (colKeys n).map (fun k => if k = L.j then 1 else 0) := by
        apply List.map_congr_left
        intro k _
        simp [colStart, h1]
      rw [this, sum_map_ite_eq, List.count_eq_one_of_mem (nodup_colKeys n) (ghost h1).1]
      simp [h1]
    · have : (colKeys n).map (colStart n L) = (colKeys n).map (fun _ => 0) := by
        apply List.map_congr_left
        intro k _
        simp [colStart, h1]
      rw [this]
      simp [h1]
  have htot := sum_colLen hn
  have hlen : (layoutExps n L).length =
      ((colKeys n).map (fun k => (((L.groups k).flatMap id).map Prod.fst).length)).sum +
        L.junk.length + (if n % 4 = 1 then 2 else 0) := by
    unfold layoutExps
    rw [List.length_append, List.length_append, List.length_flatMap]
    congr 1
    split_ifs <;> rfl
  rw [hlen]
  unfold start1 at len2
  split_ifs at hstart len2 ⊢ <;> omega

/-- **Counting reduction of `LayoutOK.cover`.** Given the `len` and `ghost` fields, it suffices
that every exponent (in linear form) occurs somewhere in the layout: no nodup, no disjointness. -/
theorem cover_of_surj {n : ℕ} {L : Layout} (hn : 2 ≤ n)
    (len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
      start1 n + L.junk.length = colLen n 1)
    (ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ 2 * n < 4 * (L.j * L.j) ∧ L.j * L.j ≤ 2 * n)
    (surj : ∀ x, 1 ≤ x → x ≤ 2 * n →
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) →
      ¬ (n % 4 = 1 ∧ x = L.j * L.j) → x ∈ layoutExps n L) :
    (layoutExps n L).Perm (expList n L.j) := by
  have hj : n % 4 = 1 → (L.j * L.j) % 2 = 1 ∧ n < 2 * (L.j * L.j) ∧ L.j * L.j ≤ 2 * n := by
    intro h1
    obtain ⟨hmem, h2, h3⟩ := ghost h1
    rw [mem_colKeys] at hmem
    refine ⟨?_, by omega, h3⟩
    rw [Nat.mul_mod, hmem.1]
  refine perm_of_cover (nodup_expList n L.j) ?_ (fun x hx => ?_)
  · rw [length_layoutExps hn len ghost, length_expList hn hj]
  · rw [mem_expList] at hx
    exact surj x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

end PowerProducts.Cover

/-! ## Defs of `research/binary_final/PartitionPart.lean` (commit 1fa1262, copied verbatim)

When pasting this file after `PartitionPart.lean`, delete this section. -/

namespace PowerProducts.BinaryObligations

/-- A zero-sum partition of the exponents, with the column demands. -/
structure Partition where
  /-- the signed groups (each to be zero-sum) -/
  groups : List SignedGroup
  /-- the group sizes column `k` needs, in position order -/
  demand : ℕ → List ℕ
  /-- column-1 exponents in position order from `start1 n` -/
  junk : List ℕ
  /-- square gadget data (used only when `n % 4 = 1`), as in `Layout` -/
  j : ℕ
  e : ℕ

/-- the ghost/junk part of a partition as a layout with no column groups -/
def Partition.frame (P : Partition) : Layout := ⟨fun _ => [], P.junk, P.j, P.e⟩

def partExps (n : ℕ) (P : Partition) : List ℕ :=
  (P.groups.flatMap id).map Prod.fst ++ P.junk ++
    (if n % 4 = 1 then [P.e, 2 * P.e] else [])

end PowerProducts.BinaryObligations

/-! ## Part C2: the counting reduction for `PartitionOK.cover`, membership unfolding -/

namespace PowerProducts.Cover

open PowerProducts.BinaryObligations

/-- **Column demand count.** If the columns `k ∈ colKeys n` are filled by `d k` cells (plus the
square-gadget cell of column `j` when `n ≡ 1 mod 4`) and column 1 by `c` cells from `start1 n`,
then `Σ d k + c`, plus the two gadget exponents when `n ≡ 1 (mod 4)`, is exactly `n`. -/
theorem column_demand_count {n j : ℕ} (hn : 2 ≤ n) (d : ℕ → ℕ) (c : ℕ)
    (hd : ∀ k ∈ colKeys n, (if n % 4 = 1 ∧ k = j then 1 else 0) + d k = colLen n k)
    (hc : start1 n + c = colLen n 1) (hj : n % 4 = 1 → j ∈ colKeys n) :
    ((colKeys n).map d).sum + c + (if n % 4 = 1 then 2 else 0) = n := by
  have hcols : ((colKeys n).map d).sum +
      ((colKeys n).map (fun k => if n % 4 = 1 ∧ k = j then 1 else 0)).sum =
      ((colKeys n).map (colLen n)).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [← hd k hk, Nat.add_comm]
  have hstart : ((colKeys n).map (fun k => if n % 4 = 1 ∧ k = j then 1 else 0)).sum =
      if n % 4 = 1 then 1 else 0 := by
    by_cases h1 : n % 4 = 1
    · have : (colKeys n).map (fun k => if n % 4 = 1 ∧ k = j then 1 else 0) =
          (colKeys n).map (fun k => if k = j then 1 else 0) := by
        apply List.map_congr_left
        intro k _
        simp [h1]
      rw [this, sum_map_ite_eq, List.count_eq_one_of_mem (nodup_colKeys n) (hj h1)]
      simp [h1]
    · simp [h1]
  have htot := sum_colLen hn
  unfold start1 at hc
  split_ifs at hstart hc ⊢ <;> omega

theorem sum_flatMap_eq (K : List ℕ) (f : ℕ → List ℕ) :
    (K.flatMap f).sum = (K.map (fun k => (f k).sum)).sum := by
  induction K with
  | nil => rfl
  | cons k K ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem mem_map_fst_flatMap_id {G : List SignedGroup} {x : ℕ} :
    x ∈ (G.flatMap id).map Prod.fst ↔ ∃ g ∈ G, ∃ b, (x, b) ∈ g := by
  simp only [List.mem_map, List.mem_flatMap, id]
  constructor
  · rintro ⟨⟨y, b⟩, ⟨g, hg, hp⟩, rfl⟩
    exact ⟨g, hg, b, hp⟩
  · rintro ⟨g, hg, b, hp⟩
    exact ⟨(x, b), ⟨g, hg, hp⟩, rfl⟩

/-- **Membership in the exponents of a partition**, unfolded. -/
theorem mem_partExps {n : ℕ} {P : Partition} {x : ℕ} :
    x ∈ partExps n P ↔ (∃ g ∈ P.groups, ∃ b, (x, b) ∈ g) ∨ x ∈ P.junk ∨
      (n % 4 = 1 ∧ (x = P.e ∨ x = 2 * P.e)) := by
  unfold partExps
  rw [List.mem_append, List.mem_append, mem_map_fst_flatMap_id, or_assoc]
  split_ifs with h <;> simp [h]

/-- **Membership in the exponents of a layout**, unfolded. -/
theorem mem_layoutExps {n : ℕ} {L : Layout} {x : ℕ} :
    x ∈ layoutExps n L ↔ (∃ k ∈ colKeys n, ∃ g ∈ L.groups k, ∃ b, (x, b) ∈ g) ∨ x ∈ L.junk ∨
      (n % 4 = 1 ∧ (x = L.e ∨ x = 2 * L.e)) := by
  unfold layoutExps
  rw [List.mem_append, List.mem_append, List.mem_flatMap, or_assoc]
  simp only [mem_map_fst_flatMap_id]
  split_ifs with h <;> simp [h]

/-- **A partition uses exactly `n` exponents** (from `len`, `sizesMatch` and `ghost` alone). -/
theorem length_partExps {n : ℕ} {P : Partition} (hn : 2 ≤ n)
    (len : (∀ k ∈ colKeys n, colStart n P.frame k + (P.demand k).sum = colLen n k) ∧
      start1 n + P.junk.length = colLen n 1)
    (sizesMatch : (P.groups.map List.length).Perm ((colKeys n).flatMap P.demand))
    (ghost : n % 4 = 1 → P.j ∈ colKeys n ∧ 2 * n < 4 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n) :
    (partExps n P).length = n := by
  have hg : ((P.groups.flatMap id).map Prod.fst).length =
      ((colKeys n).map (fun k => (P.demand k).sum)).sum := by
    rw [List.length_map, List.length_flatMap, ← sum_flatMap_eq, ← sizesMatch.sum_eq]
    rfl
  have hcount := column_demand_count (j := P.j) hn (fun k => (P.demand k).sum) P.junk.length
    (fun k hk => len.1 k hk) len.2 (fun h1 => (ghost h1).1)
  have hlen : (partExps n P).length = ((P.groups.flatMap id).map Prod.fst).length +
      P.junk.length + (if n % 4 = 1 then 2 else 0) := by
    unfold partExps
    rw [List.length_append, List.length_append]
    congr 1
    split_ifs <;> rfl
  rw [hlen, hg]
  exact hcount

/-- **Counting reduction of `PartitionOK.cover`.** Given the `len`, `sizesMatch` and `ghost`
fields, it suffices that every exponent (in linear form) occurs in some group, in the junk or in
the square gadget: no nodup, no disjointness. -/
theorem cover_of_surj_partition {n : ℕ} {P : Partition} (hn : 2 ≤ n)
    (len : (∀ k ∈ colKeys n, colStart n P.frame k + (P.demand k).sum = colLen n k) ∧
      start1 n + P.junk.length = colLen n 1)
    (sizesMatch : (P.groups.map List.length).Perm ((colKeys n).flatMap P.demand))
    (ghost : n % 4 = 1 → P.j ∈ colKeys n ∧ 2 * n < 4 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n)
    (surj : ∀ x, 1 ≤ x → x ≤ 2 * n →
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) →
      ¬ (n % 4 = 1 ∧ x = P.j * P.j) → x ∈ partExps n P) :
    (partExps n P).Perm (expList n P.j) := by
  have hj : n % 4 = 1 → (P.j * P.j) % 2 = 1 ∧ n < 2 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n := by
    intro h1
    obtain ⟨hmem, h2, h3⟩ := ghost h1
    rw [mem_colKeys] at hmem
    refine ⟨?_, by omega, h3⟩
    rw [Nat.mul_mod, hmem.1]
  refine perm_of_cover (nodup_expList n P.j) ?_ (fun x hx => ?_)
  · rw [length_partExps hn len sizesMatch ghost, length_expList hn hj]
  · rw [mem_expList] at hx
    exact surj x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

/-- Surjective half of `mem_apCells`, for the counting route: a number in the right interval and
residue class is a cell of the progression. -/
theorem mem_apCells_of {a d m x : ℕ} (hd : 0 < d) (h1 : a ≤ x) (h2 : x < a + d * m)
    (h3 : x % d = a % d) : x ∈ apCells a d m :=
  (mem_apCells hd).mpr ⟨h1, h2, h3⟩

/-- Surjective half of `mem_familyCells`: exhibit the step. -/
theorem mem_familyCells_of {J : ℕ} {f : ℕ → List ℕ} {x : ℕ} (j : ℕ) (hj : j < J)
    (hx : x ∈ f j) : x ∈ familyCells J f :=
  mem_familyCells.mpr ⟨j, hj, hx⟩

end PowerProducts.Cover

section Axioms
open PowerProducts.Cover
#print axioms isPermOfRange_of_nodup_mem
#print axioms isPermOfRange_of_cover
#print axioms valid_of_cover
#print axioms valid_of_bases_exps
#print axioms perm_of_pieces
#print axioms isPermOfRange_of_pieces
#print axioms valid_of_pieces
#print axioms O2_exactCover_proof
#print axioms O1_baseEnum_proof
#print axioms four_oddPart_le_iff
#print axioms mem_expList
#print axioms perm_expList_of_pieces
#print axioms mem_apCells
#print axioms nodup_familyCells
#print axioms familyCells_triple_perm
#print axioms toy_cover
#print axioms toy_cover_counting
#print axioms family_example
#print axioms triple_example
#print axioms length_baseList
#print axioms length_expList
#print axioms length_layoutExps
#print axioms cover_of_surj
#print axioms column_demand_count
#print axioms mem_partExps
#print axioms mem_layoutExps
#print axioms length_partExps
#print axioms cover_of_surj_partition
end Axioms
