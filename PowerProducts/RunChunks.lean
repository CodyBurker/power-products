import Mathlib
import PowerProducts.Chunks
import PowerProducts.ClassDecomp

/-!
# Chunk squares of a class run with deletions (scratch, M1; `research/asymptotic_proof.md` §3.1)

A class run `s · ρ_i`, `i ∈ [lo, hi)`, with the numbers of a finite set `D` deleted, is cut into
chunk squares (shape `(s·g, 210·s)`, `g ∈ {2,4,6,8,10}`) plus at most `95 · (|D| + 1)` leftovers
(`run_chunks`). The deleted indices cut the run into at most `k + 1` maximal sub-runs, where `k`
is the number of deleted indices in the run; each sub-run leaves `≤ 95` leftovers
(`run_chunks_free`, `run_chunks_aux`).
-/

namespace PowerProducts

open scoped List

/-- The properties of a chunk square of class `s`, in additive form. -/
def ChunkSq (s : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  IsSq q ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 = q.1 + 210 * s ∧
    ∃ g ∈ ({2, 4, 6, 8, 10} : Finset ℕ), q.2.1 = q.1 + s * g

theorem runQuads_chunkSq (s c m : ℕ) (hs : 0 < s) : ∀ q ∈ runQuads s c m, ChunkSq s q := by
  intro q hq
  have hsq := runQuads_isSq s c m q hq
  simp only [runQuads, List.mem_flatMap] at hq
  obtain ⟨j, -, hj⟩ := hq
  obtain ⟨h1, h2, h3, g, hg, h4⟩ := chunkQuads_shape s _ hs q hj
  simp only [shape] at h3 h4
  exact ⟨hsq, h1, h2, by omega, g, hg, by omega⟩

/-- A run without deletions: chunk squares plus `≤ 95` leftovers. -/
theorem run_chunks_free (s lo n : ℕ) (hs : 0 < s) :
    ∃ (Q : List (ℕ × ℕ × ℕ × ℕ)) (L : List ℕ),
      ((List.range' lo n).map (fun i => s * rho i)).Perm (Q.flatMap sqList ++ L) ∧
      (∀ q ∈ Q, ChunkSq s q) ∧ L.length ≤ 95 := by
  refine ⟨runQuads s lo (n / 96),
    (List.range' (lo + 96 * (n / 96)) (n % 96)).map (fun i => s * rho i), ?_,
    runQuads_chunkSq s lo _ hs, ?_⟩
  · have e : List.range' lo n =
        List.range' lo (96 * (n / 96)) ++ List.range' (lo + 96 * (n / 96)) (n % 96) := by
      rw [List.range'_append_1]
      congr 1
      omega
    rw [e, List.map_append]
    exact (runQuads_flat s lo _).symm.append (List.Perm.refl _)
  · simp only [List.length_map, List.length_range']
    omega

/-- Index form, for any set of deleted indices `p`: at most `95` leftovers per maximal sub-run,
and at most `(#deleted indices in the run) + 1` sub-runs. -/
theorem run_chunks_aux (s : ℕ) (hs : 0 < s) (p : ℕ → Prop) [DecidablePred p] :
    ∀ n lo, ∃ (Q : List (ℕ × ℕ × ℕ × ℕ)) (L : List ℕ),
      (((List.range' lo n).filter (fun i => ¬ p i)).map (fun i => s * rho i)).Perm
        (Q.flatMap sqList ++ L) ∧
      (∀ q ∈ Q, ChunkSq s q) ∧
      L.length ≤ 95 * ((List.range' lo n).countP (fun i => p i) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo
  by_cases h : ∃ i ∈ List.range' lo n, p i
  · obtain ⟨j, hj, hpj⟩ := h
    rw [List.mem_range'_1] at hj
    have e : List.range' lo n =
        List.range' lo (j - lo) ++ j :: List.range' (j + 1) (n - (j - lo) - 1) := by
      have e1 : j :: List.range' (j + 1) (n - (j - lo) - 1) =
          List.range' (lo + (j - lo)) (n - (j - lo)) := by
        rw [show lo + (j - lo) = j by omega, show n - (j - lo) = (n - (j - lo) - 1) + 1 by omega,
          List.range'_succ, Nat.add_sub_cancel]
      rw [e1, List.range'_append_1]
      congr 1
      omega
    obtain ⟨Q1, L1, h1, hq1, hl1⟩ := ih (j - lo) (by omega) lo
    obtain ⟨Q2, L2, h2, hq2, hl2⟩ := ih (n - (j - lo) - 1) (by omega) (j + 1)
    refine ⟨Q1 ++ Q2, L1 ++ L2, ?_, ?_, ?_⟩
    · rw [e, List.filter_append, List.filter_cons_of_neg (by simpa using hpj), List.map_append,
        List.flatMap_append]
      refine (h1.append h2).trans ?_
      exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      exacts [hq1 q hq, hq2 q hq]
    · rw [e, List.countP_append, List.countP_cons_of_pos (by simpa using hpj),
        List.length_append]
      omega
  · push Not at h
    have hf : (List.range' lo n).filter (fun i => ¬ p i) = List.range' lo n :=
      List.filter_eq_self.2 (fun a ha => by simpa using h a ha)
    have hc : (List.range' lo n).countP (fun i => p i) = 0 :=
      List.countP_eq_zero.2 (fun a ha => by simpa using h a ha)
    obtain ⟨Q, L, h1, h2, h3⟩ := run_chunks_free s lo n hs
    exact ⟨Q, L, by rw [hf]; exact h1, h2, by rw [hc]; omega⟩

/-- The number of run indices whose value is deleted is at most `|D|`. -/
theorem countP_deleted_le (s lo n : ℕ) (hs : 0 < s) (D : Finset ℕ) :
    (List.range' lo n).countP (fun i => s * rho i ∈ D) ≤ D.card := by
  rw [List.countP_eq_length_filter]
  set l := (List.range' lo n).filter (fun i => s * rho i ∈ D)
  have hnd : (l.map (fun i => s * rho i)).Nodup := by
    refine ((List.nodup_range' ..).filter _).map ?_
    intro i j hij
    exact rho_strictMono.injective (Nat.eq_of_mul_eq_mul_left hs hij)
  have hsub : (l.map (fun i => s * rho i)).toFinset ⊆ D := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, l, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
    exact hi
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
  exact this

/-- **Run chunks.** A class run `s · ρ_i` (`lo ≤ i < hi`) with the numbers of `D` deleted is
chunk squares of shape `(s·g, 210·s)` plus at most `95 (|D| + 1)` leftovers. -/
theorem run_chunks (s lo hi : ℕ) (hs : 0 < s) (D : Finset ℕ) :
    ∃ (Q : List (ℕ × ℕ × ℕ × ℕ)) (L : List ℕ),
      ((((List.range' lo (hi - lo)).map (fun i => s * rho i)).filter (fun x => x ∉ D))).Perm
        (Q.flatMap sqList ++ L) ∧
      (∀ q ∈ Q, IsSq q ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 = q.1 + 210 * s ∧
        ∃ g ∈ ({2, 4, 6, 8, 10} : Finset ℕ), q.2.1 = q.1 + s * g) ∧
      L.length ≤ 95 * (D.card + 1) := by
  obtain ⟨Q, L, h1, h2, h3⟩ := run_chunks_aux s hs (fun i => s * rho i ∈ D) (hi - lo) lo
  refine ⟨Q, L, ?_, h2, ?_⟩
  · rw [List.filter_map]
    exact h1
  · have := countP_deleted_le s lo (hi - lo) hs D
    calc L.length ≤ 95 * ((List.range' lo (hi - lo)).countP (fun i => s * rho i ∈ D) + 1) := h3
      _ ≤ 95 * (D.card + 1) := by omega

end PowerProducts
