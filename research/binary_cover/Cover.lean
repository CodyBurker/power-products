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
end Axioms
