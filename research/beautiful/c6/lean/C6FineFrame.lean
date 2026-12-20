import FC.Crumbs
import LN.Balance

/-!
# C6FineFrame — the frame theorem of "coins, crumbs, change" with the FINE WEIGHT (Agent C2)

A variant of `FC.solution_of_crumbs` (agent LF, branch `exp/fc-lean`) in which the balance is
paid by Agent C's fine weight instead of the bank and the parity switch:

* column 1 holds, from the bottom, the fine weight `d, a, b, c` on the cells `1, 2, 4, 8`
  (`a, b` on one side, `c` on the other; `{a, b, c, d} = {v − 3, v − 1, v, v + 1}`), then the
  crumbs `cr` on the cells `16, 32, …` (one side; their torque `torqueFrom 4 cr` is the offset),
  then quads; **column 1 may be full** (no quads at all): only `r + 4 + up ≤ height` is assumed;
* the scale runs over **all** blocks (coins included, each in one fixed order) and stops at any
  residual `|R| ≤ 11`; the fine weight pays `R` exactly.

Compared with `solution_of_crumbs`: no `hpar`, no bank (`Qa`, `xs`, `IsAPQuad`, `hK`, `2 ≤ K`);
`hg` has the constant `11` instead of `10 K`; `hE` reads `torqueFrom 4 cr ≤ 11 + Σ |D|`;
`Room`'s `+ 3` is gone (`RoomF`). Kernel-checked; no `sorry`.
-/

set_option linter.deprecated false

namespace PowerProducts.C6FF

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

/-! ## 1. A frame theorem with an arbitrary balanced choice, columns of usable height 0 allowed -/

theorem assign_not_mem (use : ℕ → ℕ) : ∀ (ks : List ℕ) (T3 T5 T6 Q : List Block) (j : ℕ),
    j ∉ ks → assign use ks T3 T5 T6 Q j = []
  | [], _, _, _, _, _, _ => rfl
  | k :: ks, T3, T5, T6, Q, j, hj => by
      have h1 : j ≠ k := fun h => hj (h ▸ List.mem_cons_self)
      have h2 : j ∉ ks := fun h => hj (List.mem_cons_of_mem _ h)
      simp only [assign, h1, if_false]
      exact assign_not_mem use ks _ _ _ _ j h2

theorem sum_map_filter (f : ℕ → ℕ) (q : ℕ → Bool) : ∀ l : List ℕ,
    (∀ k ∈ l, q k = false → f k = 0) → ((l.filter q).map f).sum = (l.map f).sum
  | [], _ => rfl
  | k :: l, h => by
      have ih := sum_map_filter f q l (fun j hj => h j (List.mem_cons_of_mem _ hj))
      by_cases hq : q k = true
      · simp [hq, ih]
      · have : f k = 0 := h k List.mem_cons_self (by simpa using hq)
        simp [hq, ih, this]

theorem flatMap_filter {β : Type} (f : ℕ → List β) (q : ℕ → Bool) : ∀ l : List ℕ,
    (∀ k ∈ l, q k = false → f k = []) → (l.filter q).flatMap f = l.flatMap f
  | [], _ => rfl
  | k :: l, h => by
      have ih := flatMap_filter f q l (fun j hj => h j (List.mem_cons_of_mem _ hj))
      by_cases hq : q k = true
      · simp [hq, ih]
      · have : f k = [] := h k List.mem_cons_self (by simpa using hq)
        simp [hq, ih, this]

theorem classCount_filter (use : ℕ → ℕ) (l : List ℕ) {r : ℕ} (hr : r ≠ 0) :
    classCount use (l.filter fun k => use k != 0) r = classCount use l r := by
  unfold classCount
  rw [List.countP_filter]
  refine List.countP_congr fun k _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, fun h0 => hr (by rw [← h, h0])⟩

/-- **Frame theorem with a free choice.** As `solution_of_inventory_offset`, but (1) a column may
have usable height `0`; (2) the balance is any choice `bs'` of the blocks `F` (each related to
its block by `Rel`) that balances the pieces exactly. -/
theorem solution_of_inventory_free (n : ℕ) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
    (pieces : List Piece)
    (huse : ∀ k ∈ oddCols (2 * n), (use k = 0 ∨ 3 ≤ use k) ∧ start k + use k ≤ height (2 * n) k)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount use (oddCols (2 * n)) 3)
    (c5 : T5.length = classCount use (oddCols (2 * n)) 1)
    (c6 : T6.length = classCount use (oddCols (2 * n)) 2)
    (hcount : (frameBases (2 * n)).length + (pieces.flatMap Piece.cells).length +
        (pieces.flatMap Piece.exps).length =
        2 * (uncoveredU (2 * n) start use).length + (frameExps (2 * n)).length)
    (hnum : (pieces.flatMap Piece.cells ++ (T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncoveredU (2 * n) start use ++ frameExps (2 * n)))
    (hvalid : ∀ p ∈ pieces, p.Valid)
    (F : List Block) (hsplit : F.Perm (T3 ++ T5 ++ T6 ++ Q))
    (bs' : List Block) (hrel : List.Forall₂ Rel F bs')
    (hbal : (bs'.map (wsum 0)).sum + (pieces.map Piece.excess).sum = 0) :
    Nonempty (Solution n) := by
  set ks := (oddCols (2 * n)).filter fun k => use k != 0 with hks
  have hz : ∀ k ∈ oddCols (2 * n), (fun k => use k != 0) k = false → use k = 0 := by
    intro k _ h; simpa using h
  have hks3 : ∀ k ∈ ks, 3 ≤ use k := by
    intro k hk
    rw [hks, List.mem_filter] at hk
    rcases (huse k hk.1).1 with h | h
    · simp [h] at hk
    · exact h
  -- the number of quads is forced by the board count
  have hsumU : (((oddCols (2 * n)).map fun k =>
      (uncoveredCol (2 * n) k (start k) (use k)).length).sum) +
      ((oddCols (2 * n)).map use).sum = ((oddCols (2 * n)).map (height (2 * n))).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [length_uncoveredCol]
    have := (huse k hk).2
    omega
  have hlenU : (uncoveredU (2 * n) start use).length =
      ((oddCols (2 * n)).map fun k => (uncoveredCol (2 * n) k (start k) (use k)).length).sum := by
    simp [uncoveredU, List.length_flatMap]
  have hB := card_frameBases (2 * n)
  have hS := sum_use use ks hks3
  have hSu : (ks.map use).sum = ((oddCols (2 * n)).map use).sum :=
    sum_map_filter use _ _ hz
  have hQs : quadSum use ks = quadSum use (oddCols (2 * n)) := by
    unfold quadSum
    exact sum_map_filter (fun k => quadsOf (use k)) _ _ (fun k hk h => by
      rw [hz k hk h]; rfl)
  have e3 := classCount_filter use (oddCols (2 * n)) (r := 3) (by norm_num)
  have e1 := classCount_filter use (oddCols (2 * n)) (r := 1) (by norm_num)
  have e2 := classCount_filter use (oddCols (2 * n)) (r := 2) (by norm_num)
  rw [← hks] at e3 e1 e2
  have hI := blocksLen_inventory T3 T5 T6 Q l3 l5 l6 l4
  have hn := hnum.length_eq
  simp only [List.length_append, length_flatMap_fst] at hn
  rw [e3, e1, e2, hSu] at hS
  have hq : Q.length = quadSum use ks := by
    rw [hQs]
    rw [hQs] at hS
    omega
  obtain ⟨hlen, hperm⟩ := assign_spec use ks T3 T5 T6 Q
    ((List.Nodup.filter _ List.nodup_range').filter _) hks3 l3 l5 l6 l4
    (by rw [e3]; exact c3) (by rw [e1]; exact c5) (by rw [e2]; exact c6) hq
  set blocks := assign use ks T3 T5 T6 Q
  have hnil : ∀ k ∈ oddCols (2 * n), (fun k => use k != 0) k = false → blocks k = [] := by
    intro k hk h
    refine assign_not_mem use ks T3 T5 T6 Q k ?_
    rw [hks, List.mem_filter]
    rintro ⟨_, h'⟩
    have h2 : (use k != 0) = false := h
    rw [h2] at h'
    exact Bool.false_ne_true h'
  have hlen' : ∀ k ∈ oddCols (2 * n), blocksLen (blocks k) = use k := by
    intro k hk
    by_cases h : (fun k => use k != 0) k = true
    · exact hlen k (by rw [hks, List.mem_filter]; exact ⟨hk, h⟩)
    · have h' : (fun k => use k != 0) k = false := by simpa using h
      have e := hz k hk h'
      rw [hnil k hk h', e]
      rfl
  have hflat : (oddCols (2 * n)).flatMap blocks = ks.flatMap blocks :=
    (flatMap_filter blocks _ _ hnil).symm
  have hperm' : ((oddCols (2 * n)).flatMap blocks).Perm (T3 ++ T5 ++ T6 ++ Q) := by
    rw [hflat]; exact hperm
  have hunc : uncovered (2 * n) start blocks = uncoveredU (2 * n) start use := by
    unfold uncovered uncoveredU
    refine List.flatMap_congr ?_
    intro k hk
    rw [hlen' k hk]
  refine solution_of_columns_choice n start blocks pieces ?_ ?_ ?_ hvalid F bs'
    (hsplit.trans hperm'.symm) hrel hbal
  · intro k hk; rw [hlen' k hk]; exact (huse k hk).2
  · rw [hunc]
    have hp := (hperm'.flatMap_right (List.map Prod.fst))
    rw [List.perm_iff_count] at hp hnum ⊢
    intro a
    have h1 := hp a; have h2 := hnum a
    simp only [List.count_append] at h1 h2 ⊢
    omega
  · intro k hk b hb hnil'
    have := hperm'.subset (List.mem_flatMap.2 ⟨k, hk, hb⟩)
    subst hnil'
    simp only [List.mem_append] at this
    rcases this with ((h | h) | h) | h
    · exact absurd (l3 _ h) (by simp)
    · exact absurd (l5 _ h) (by simp)
    · exact absurd (l6 _ h) (by simp)
    · exact absurd (l4 _ h) (by simp)

end PowerProducts.C6FF

#print axioms PowerProducts.C6FF.solution_of_inventory_free
