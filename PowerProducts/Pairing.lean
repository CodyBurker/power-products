import PowerProducts.Squares

/-!
# Pairing lemmas (scratch, M1)

* `pairUp`: consecutive pairing of a list, with at most one leftover element.
* `exists_key_pairs`: a list can be permuted into pairs with equal keys plus a leftover with
  pairwise distinct keys.
* `exists_diff_squares`: pairs `(x, y)` with `x ≤ y` group by difference `y - x` into additive
  squares plus at most one leftover pair per difference.
-/

namespace PowerProducts

open scoped List

/-- Consecutive pairing of a list; the second component is the leftover (length ≤ 1). -/
def pairUp {α : Type*} : List α → List (α × α) × List α
  | a :: b :: l => ((a, b) :: (pairUp l).1, (pairUp l).2)
  | l => ([], l)

@[simp] theorem pairUp_nil {α : Type*} : pairUp ([] : List α) = ([], []) := by
  simp [pairUp]

@[simp] theorem pairUp_single {α : Type*} (a : α) : pairUp [a] = ([], [a]) := by
  simp [pairUp]

@[simp] theorem pairUp_cons_cons {α : Type*} (a b : α) (l : List α) :
    pairUp (a :: b :: l) = ((a, b) :: (pairUp l).1, (pairUp l).2) := by
  simp [pairUp]

theorem pairUp_flat {α : Type*} :
    ∀ l : List α, (pairUp l).1.flatMap (fun p => [p.1, p.2]) ++ (pairUp l).2 = l
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    simp only [pairUp_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [pairUp_flat l]

theorem pairUp_left_length {α : Type*} : ∀ l : List α, (pairUp l).2.length ≤ 1
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by simpa using pairUp_left_length l

theorem pairUp_left_length_even {α : Type*} :
    ∀ (l : List α), l.length % 2 = 0 → (pairUp l).2 = []
  | [], _ => by simp
  | [a], h => by simp at h
  | a :: b :: l, h => by
    simp only [pairUp_cons_cons]
    exact pairUp_left_length_even l (by simp at h; omega)

/-- The pairs of `pairUp` are consecutive elements of `l`; in particular `[p.1, p.2]` is a
sublist of `l`. -/
theorem pairUp_sublist {α : Type*} : ∀ (l : List α), ∀ p ∈ (pairUp l).1, [p.1, p.2] <+ l
  | [], p, hp => by simp at hp
  | [a], p, hp => by simp at hp
  | a :: b :: l, p, hp => by
    simp only [pairUp_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact List.cons_sublist_cons.2 (List.cons_sublist_cons.2 (List.nil_sublist _))
    · exact ((pairUp_sublist l p hp).cons b).cons a

theorem pairUp_lt {l : List ℕ} (h : l.Pairwise (· < ·)) : ∀ p ∈ (pairUp l).1, p.1 < p.2 := by
  intro p hp
  have := h.sublist (pairUp_sublist l p hp)
  simpa using this

/-- Group by a key: pairs with equal keys, at most one leftover per key value. -/
theorem exists_key_pairs {α β : Type*} [DecidableEq β] (f : α → β) (l : List α) :
    ∃ (P : List (α × α)) (L : List α), l.Perm (P.flatMap (fun p => [p.1, p.2]) ++ L) ∧
      (∀ p ∈ P, f p.1 = f p.2) ∧ (L.map f).Nodup := by
  induction l with
  | nil => exact ⟨[], [], by simp, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨P, L, hperm, hkey, hnd⟩ := ih
    by_cases hex : ∃ b ∈ L, f b = f a
    · obtain ⟨b, hb, hfb⟩ := hex
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
      refine ⟨(a, b) :: P, s ++ t, ?_, ?_, ?_⟩
      · refine (hperm.cons a).trans ?_
        simp only [List.flatMap_cons, List.cons_append, List.nil_append]
        refine List.Perm.cons a ?_
        refine (List.Perm.append_left _ List.perm_middle).trans ?_
        exact List.perm_middle
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hfb.symm
        · exact hkey p hp
      · refine hnd.sublist ?_
        simp only [List.map_append, List.map_cons]
        exact List.Sublist.append_left (List.sublist_cons_self _ _) _
    · refine ⟨P, a :: L, ?_, hkey, ?_⟩
      · exact (hperm.cons a).trans List.perm_middle.symm
      · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
        exact ⟨fun b hb hfb => hex ⟨b, hb, hfb⟩, hnd⟩

/-- Two pairs with the same difference make a square. -/
theorem pairs_same_diff_isSq (a b d : ℕ) : IsSq (a, a + d, b, b + d) := by
  simp only [IsSq]; omega

/-- Pairs `(x, y)` with `x ≤ y`, grouped by difference `y - x`: squares plus at most one
leftover pair per difference. (The hypothesis `x ≤ y` is needed: for `l = [(5, 3), (7, 2)]`
both truncated differences are `0` but no square can be formed.) -/
theorem exists_diff_squares (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 ≤ p.2) :
    ∃ (Q : List (ℕ × ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)),
      (∀ q ∈ Q, IsSq q) ∧
      (l.flatMap pairList).Perm (Q.flatMap sqList ++ L.flatMap pairList) ∧
      (∀ p ∈ L, p ∈ l) ∧ (L.map (fun p => p.2 - p.1)).Nodup ∧
      (∀ q ∈ Q, ∃ p ∈ l, ∃ p' ∈ l, q = (p.1, p.2, p'.1, p'.2) ∧ p.2 - p.1 = p'.2 - p'.1) := by
  obtain ⟨P, L, hperm, hkey, hnd⟩ := exists_key_pairs (fun p : ℕ × ℕ => p.2 - p.1) l
  have hmemP : ∀ pp ∈ P, pp.1 ∈ l ∧ pp.2 ∈ l := by
    intro pp hpp
    constructor <;>
    · refine hperm.symm.subset (List.mem_append_left _ (List.mem_flatMap.2 ⟨pp, hpp, ?_⟩))
      simp
  have hmemL : ∀ p ∈ L, p ∈ l := fun p hp => hperm.symm.subset (List.mem_append_right _ hp)
  have hflat : ∀ P' : List ((ℕ × ℕ) × (ℕ × ℕ)),
      ((P'.flatMap (fun p => [p.1, p.2])).flatMap pairList) =
        (P'.map (fun pp => (pp.1.1, pp.1.2, pp.2.1, pp.2.2))).flatMap sqList := by
    intro P'
    induction P' with
    | nil => rfl
    | cons pp P' ih =>
      simp only [List.flatMap_cons, List.map_cons, ih, pairList, sqList, List.cons_append,
        List.nil_append]
  refine ⟨P.map (fun pp => (pp.1.1, pp.1.2, pp.2.1, pp.2.2)), L, ?_, ?_, hmemL, hnd, ?_⟩
  · intro q hq
    obtain ⟨pp, hpp, rfl⟩ := List.mem_map.1 hq
    have h1 := hl _ (hmemP pp hpp).1
    have h2 := hl _ (hmemP pp hpp).2
    have hk := hkey pp hpp
    simp only [IsSq]
    omega
  · refine (hperm.flatMap_right pairList).trans ?_
    rw [List.flatMap_append, hflat]
  · intro q hq
    obtain ⟨pp, hpp, rfl⟩ := List.mem_map.1 hq
    exact ⟨pp.1, (hmemP pp hpp).1, pp.2, (hmemP pp hpp).2, rfl, hkey pp hpp⟩

end PowerProducts
