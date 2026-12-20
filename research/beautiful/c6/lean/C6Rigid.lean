import LN.Counting

/-!
# C6 — rigidity of the frame (Agent C, adjustment 6)

A solution of the original puzzle is *column-balanced* when, for every odd `m ≥ 3`, the exponents
of the bases `m·2^j` on the left add up to those on the right (each odd column cancels on its own).

* `bases_in_frame_of_columnBalanced`: in a column-balanced solution every base is a frame base
  (its odd part is at most `N/4`). Column boundaries cannot be adjusted.
* `not_columnBalanced_of_mod4_eq_one`: for `n ≡ 1 (mod 4)` no solution is column-balanced: an
  identity across columns (such as the square) is unavoidable.
* `bases_eq_frame_of_columnBalanced`: for `n ≡ 0, 3 (mod 4)` the bases of a column-balanced
  solution are exactly the frame bases.
-/

namespace PowerProducts.C6

open PowerProducts PowerProducts.TileFrame

/-- sum of the exponents of the pairs whose base is exactly `a` -/
def expAt (a : ℕ) (ps : List (ℕ × ℕ)) : ℕ := (ps.map fun pr => if pr.1 = a then pr.2 else 0).sum

open Classical in
/-- sum of the exponents of the pairs whose base lies in column `m` (base `= m·2^j`) -/
noncomputable def colSum (m : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  (ps.map fun pr => if ∃ j, pr.1 = m * 2 ^ j then pr.2 else 0).sum

/-- every odd column `m ≥ 3` cancels on its own -/
def ColumnBalanced {n : ℕ} (s : Solution n) : Prop :=
  ∀ m, m % 2 = 1 → 3 ≤ m → colSum m s.lhs = colSum m s.rhs

theorem ifp {c : Prop} [Decidable c] (h : c) (a b : ℕ) : (if c then a else b) = a := by simp [h]

theorem ifn {c : Prop} [Decidable c] (h : ¬c) (a b : ℕ) : (if c then a else b) = b := by simp [h]

theorem expAt_eq_zero (a : ℕ) : ∀ ps : List (ℕ × ℕ), (∀ pr ∈ ps, pr.1 ≠ a) → expAt a ps = 0
  | [], _ => rfl
  | pr :: ps, h => by
      have ih := expAt_eq_zero a ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have h1 := h pr List.mem_cons_self
      simp only [expAt, List.map_cons, List.sum_cons, h1, ite_false] at ih ⊢
      omega

theorem expAt_eq (a e : ℕ) : ∀ ps : List (ℕ × ℕ), (ps.map Prod.fst).Nodup → (a, e) ∈ ps →
    expAt a ps = e
  | [], _, h => by simp at h
  | pr :: ps, hnd, h => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 h with h | h
      · subst h
        have h0 := expAt_eq_zero a ps (fun q hq hqa => hnd.1 (List.mem_map.2 ⟨q, hq, hqa⟩))
        simp only [expAt, List.map_cons, List.sum_cons, ite_true] at h0 ⊢
        omega
      · have ih := expAt_eq a e ps hnd.2 h
        have hne : pr.1 ≠ a := fun hpa => hnd.1 (List.mem_map.2 ⟨(a, e), h, hpa.symm⟩)
        simp only [expAt, List.map_cons, List.sum_cons, hne, ite_false] at ih ⊢
        omega

open Classical in
/-- in a column with at most two cells (`N < 4m`) the column sum is the sum over `m` and `2m` -/
theorem colSum_eq (m N : ℕ) (hm : 1 ≤ m) (hN : N < 4 * m) : ∀ ps : List (ℕ × ℕ),
    (∀ pr ∈ ps, pr.1 ≤ N) → colSum m ps = expAt m ps + expAt (2 * m) ps
  | [], _ => rfl
  | pr :: ps, h => by
      have ih := colSum_eq m N hm hN ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have hle := h pr List.mem_cons_self
      have key : (∃ j, pr.1 = m * 2 ^ j) ↔ (pr.1 = m ∨ pr.1 = 2 * m) := by
        constructor
        · rintro ⟨j, hj⟩
          rcases j with _ | _ | j
          · left; simpa using hj
          · right; rw [hj]; ring
          · exfalso
            have h4 : 4 ≤ 2 ^ (j + 1 + 1) := by
              have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
              rw [pow_succ, pow_succ]; omega
            have : m * 4 ≤ m * 2 ^ (j + 1 + 1) := Nat.mul_le_mul_left m h4
            omega
        · rintro (h | h)
          · exact ⟨0, by simp [h]⟩
          · exact ⟨1, by rw [h]; ring⟩
      have hpt : (if ∃ j, pr.1 = m * 2 ^ j then pr.2 else 0) =
          (if pr.1 = m then pr.2 else 0) + (if pr.1 = 2 * m then pr.2 else 0) := by
        by_cases h1 : pr.1 = m
        · have h2 : ¬ pr.1 = 2 * m := by omega
          rw [ifp (key.2 (Or.inl h1)), ifp h1, ifn h2]; omega
        · by_cases h2 : pr.1 = 2 * m
          · rw [ifp (key.2 (Or.inr h2)), ifn h1, ifp h2]; omega
          · rw [ifn (fun h => (key.1 h).elim h1 h2), ifn h1, ifn h2]
      simp only [colSum, expAt, List.map_cons, List.sum_cons] at ih ⊢
      rw [hpt]
      omega

theorem map_fst_sublist_flattenPairs' : ∀ ps : List (ℕ × ℕ),
    (ps.map Prod.fst).Sublist (flattenPairs ps)
  | [] => by simp
  | (a, b) :: ps => by
      simp only [List.map_cons, flattenPairs_cons]
      exact ((map_fst_sublist_flattenPairs' ps).cons b).cons_cons a

theorem map_snd_sublist_flattenPairs : ∀ ps : List (ℕ × ℕ),
    (ps.map Prod.snd).Sublist (flattenPairs ps)
  | [] => by simp
  | (a, b) :: ps => by
      simp only [List.map_cons, flattenPairs_cons]
      exact ((map_snd_sublist_flattenPairs ps).cons_cons b).cons a

/-- the exponent sums at one base `a` on the two sides: one of three shapes -/
theorem sides_at {n : ℕ} (s : Solution n) (a : ℕ) :
    (expAt a s.lhs = 0 ∧ expAt a s.rhs = 0 ∧ ∀ pr ∈ s.lhs ++ s.rhs, pr.1 ≠ a) ∨
    (∃ e, (a, e) ∈ s.lhs ++ s.rhs ∧ 1 ≤ e ∧
      ((expAt a s.lhs = e ∧ expAt a s.rhs = 0) ∨ (expAt a s.lhs = 0 ∧ expAt a s.rhs = e))) := by
  have hnd : ((s.lhs ++ s.rhs).map Prod.fst).Nodup :=
    s.nodup.sublist (map_fst_sublist_flattenPairs' _)
  rw [List.map_append, List.nodup_append] at hnd
  obtain ⟨hl, hr, hdis⟩ := hnd
  have hpos : ∀ pr ∈ s.lhs ++ s.rhs, 1 ≤ pr.2 := by
    intro pr hpr
    have : pr.2 ∈ flattenPairs (s.lhs ++ s.rhs) :=
      (map_snd_sublist_flattenPairs _).subset (List.mem_map_of_mem hpr)
    exact ((s.mem_iff).1 this).1
  by_cases h1 : ∃ e, (a, e) ∈ s.lhs
  · obtain ⟨e, he⟩ := h1
    right
    refine ⟨e, List.mem_append_left _ he, hpos _ (List.mem_append_left _ he), Or.inl ⟨?_, ?_⟩⟩
    · exact expAt_eq a e _ hl he
    · apply expAt_eq_zero
      intro pr hpr hpa
      exact hdis a (List.mem_map_of_mem (f := Prod.fst) he) pr.1
        (List.mem_map_of_mem (f := Prod.fst) hpr) hpa.symm
  · by_cases h2 : ∃ e, (a, e) ∈ s.rhs
    · obtain ⟨e, he⟩ := h2
      right
      refine ⟨e, List.mem_append_right _ he, hpos _ (List.mem_append_right _ he), Or.inr ⟨?_, ?_⟩⟩
      · apply expAt_eq_zero
        intro pr hpr hpa
        exact h1 ⟨pr.2, by rw [← hpa]; exact hpr⟩
      · exact expAt_eq a e _ hr he
    · left
      have hl0 : ∀ pr ∈ s.lhs, pr.1 ≠ a := fun pr hpr hpa => h1 ⟨pr.2, by rw [← hpa]; exact hpr⟩
      have hr0 : ∀ pr ∈ s.rhs, pr.1 ≠ a := fun pr hpr hpa => h2 ⟨pr.2, by rw [← hpa]; exact hpr⟩
      refine ⟨expAt_eq_zero a _ hl0, expAt_eq_zero a _ hr0, ?_⟩
      intro pr hpr
      rcases List.mem_append.1 hpr with h | h
      · exact hl0 pr h
      · exact hr0 pr h

/-- **Rigidity.** In a column-balanced solution every base is a frame base. -/
theorem bases_in_frame_of_columnBalanced {n : ℕ} (hn : 2 ≤ n) (s : Solution n)
    (hb : ColumnBalanced s) : ∀ pr ∈ s.lhs ++ s.rhs, pr.1 ∈ frameBases (2 * n) := by
  intro pr hpr
  have hrange : 1 ≤ pr.1 ∧ pr.1 ≤ 2 * n :=
    (s.mem_iff).1 ((map_fst_sublist_flattenPairs' _).subset (List.mem_map_of_mem hpr))
  by_contra hnot
  have hx : (pr.1 % 2 = 1 ∧ 2 * n < 4 * pr.1) ∨ (pr.1 % 4 = 2 ∧ 2 * n < 2 * pr.1) := by
    have := mem_frameBases (N := 2 * n) (x := pr.1)
    by_contra hc
    apply hnot
    rw [this]
    refine ⟨hrange.1, hrange.2, ?_⟩
    omega
  -- the odd part m and the column {m, 2m}
  obtain ⟨m, hmodd, hm4, hxm⟩ : ∃ m, m % 2 = 1 ∧ 2 * n < 4 * m ∧ (pr.1 = m ∨ pr.1 = 2 * m) := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨pr.1, h1, h2, Or.inl rfl⟩
    · exact ⟨pr.1 / 2, by omega, by omega, Or.inr (by omega)⟩
  have hm3 : 3 ≤ m := by omega
  have hle : ∀ q ∈ s.lhs ++ s.rhs, q.1 ≤ 2 * n := fun q hq =>
    ((s.mem_iff).1 ((map_fst_sublist_flattenPairs' _).subset (List.mem_map_of_mem hq))).2
  have hbal := hb m hmodd hm3
  rw [colSum_eq m (2 * n) (by omega) hm4 _ (fun q hq => hle q (List.mem_append_left _ hq)),
    colSum_eq m (2 * n) (by omega) hm4 _ (fun q hq => hle q (List.mem_append_right _ hq))] at hbal
  -- distinct bases carry distinct exponents
  have hinj : ∀ e f, (m, e) ∈ s.lhs ++ s.rhs → (2 * m, f) ∈ s.lhs ++ s.rhs → e ≠ f := by
    intro e f he hf hef
    have hnd : ((s.lhs ++ s.rhs).map Prod.snd).Nodup :=
      s.nodup.sublist (map_snd_sublist_flattenPairs _)
    have := List.inj_on_of_nodup_map hnd he hf hef
    have h1 : m = 2 * m := congrArg Prod.fst this
    omega
  rcases sides_at s m with ⟨a1, a2, a3⟩ | ⟨e, he, hepos, hE⟩ <;>
    rcases sides_at s (2 * m) with ⟨b1, b2, b3⟩ | ⟨f, hf, hfpos, hF⟩
  · rcases hxm with h | h
    · exact a3 pr hpr h
    · exact b3 pr hpr h
  · rcases hF with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · have hne := hinj e f he hf
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hF with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- the bases of a solution: `n` different numbers -/
theorem bases_nodup_length {n : ℕ} (s : Solution n) :
    ((s.lhs ++ s.rhs).map Prod.fst).Nodup ∧ ((s.lhs ++ s.rhs).map Prod.fst).length = n :=
  ⟨s.nodup.sublist (map_fst_sublist_flattenPairs' _), by
    rw [List.length_map, List.length_append]; exact s.length⟩

/-- **The square is unavoidable.** For `n ≡ 1 (mod 4)` no solution is column-balanced. -/
theorem not_columnBalanced_of_mod4_eq_one {n : ℕ} (hn : n % 4 = 1) (hn2 : 2 ≤ n) (s : Solution n) :
    ¬ ColumnBalanced s := by
  intro hb
  have hin := bases_in_frame_of_columnBalanced hn2 s hb
  obtain ⟨hnd, hlen⟩ := bases_nodup_length s
  have hsub : (s.lhs ++ s.rhs).map Prod.fst ⊆ frameBases (2 * n) := by
    intro x hx
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hx
    exact hin pr hpr
  have hle := (List.subperm_of_subset hnd hsub).length_le
  have := (card_bases_mod4 n).2.1 hn
  omega

/-- **The frame is forced.** For `n ≡ 0, 3 (mod 4)` the bases of a column-balanced solution are
exactly the frame bases. -/
theorem bases_eq_frame_of_columnBalanced {n : ℕ} (hn : n % 4 = 0 ∨ n % 4 = 3) (hn2 : 2 ≤ n)
    (s : Solution n) (hb : ColumnBalanced s) :
    ((s.lhs ++ s.rhs).map Prod.fst).Perm (frameBases (2 * n)) := by
  have hin := bases_in_frame_of_columnBalanced hn2 s hb
  obtain ⟨hnd, hlen⟩ := bases_nodup_length s
  have hsub : (s.lhs ++ s.rhs).map Prod.fst ⊆ frameBases (2 * n) := by
    intro x hx
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hx
    exact hin pr hpr
  have hcard := (card_bases_mod4 n).1 hn
  exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by omega)

end PowerProducts.C6

#print axioms PowerProducts.C6.bases_in_frame_of_columnBalanced
#print axioms PowerProducts.C6.not_columnBalanced_of_mod4_eq_one
#print axioms PowerProducts.C6.bases_eq_frame_of_columnBalanced
