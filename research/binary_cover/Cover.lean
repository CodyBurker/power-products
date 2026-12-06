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

/-! ## Defs of `research/binary_final/Obligations.lean` (frozen interface, copied verbatim)

When pasting this file after `Obligations.lean`, delete this section. -/

namespace PowerProducts.BinaryObligations

open PowerProducts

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
      (n % 4 = 1 ∧ x = 3 * j) := by
  simp [isBase, four_oddPart_le_iff hx]
  omega

/-- **Linear form of the exponent list.** `x` is an exponent iff `1 ≤ x ≤ 2n` and
(`x` odd with `2x > n`, or `x ≡ 2 (mod 4)` with `x > n`, or `x = 1` when `n ≡ 2 (mod 4)`), and
`x` is not the extra base `3j` when `n ≡ 1 (mod 4)`. All conditions are `omega`-decidable. -/
theorem mem_expList {n j x : ℕ} : x ∈ expList n j ↔
    1 ≤ x ∧ x ≤ 2 * n ∧
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) ∧
      ¬ (n % 4 = 1 ∧ x = 3 * j) := by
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
      ¬ (n % 4 = 1 ∧ x = 3 * j)) ↔ ∃ p ∈ ps, p.P x) :
    (allCells ps).Perm (expList n j) :=
  perm_of_pieces (nodup_expList n j) hd (fun x => mem_expList.trans (hcov x))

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
end Axioms
