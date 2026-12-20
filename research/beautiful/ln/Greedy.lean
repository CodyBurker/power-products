import LN.Inventory

/-!
# Order-free greedy hypothesis (agent LN)

`greedy_of_sorted`: a list sorted in decreasing order, with entries in `[0, M]`, satisfies the
greedy hypothesis for the bound `B` as soon as the entries `≤ B` add up to at least `M − B`
(TILING v3 §7: `M = 3N`, the small items include the C-triples with total `4c² ≥ 3N`).

`solution_of_inventory_unsorted`: `solution_of_inventory` with `F` in any order. The theorem
sorts `F` by `|D|`, and `hg` is replaced by `hM` + `hsmall`.
-/

namespace PowerProducts.TileFrame

open PowerProducts

theorem greedy_of_sorted (l : List ℤ) (hs : l.Pairwise (· ≥ ·)) (B M : ℤ)
    (h0 : ∀ x ∈ l, 0 ≤ x ∧ x ≤ M) (hsmall : M ≤ B + (l.filter (· ≤ B)).sum) :
    ∀ i (h : i < l.length), l[i] ≤ B + (l.drop (i + 1)).sum := by
  intro i h
  have hnn : ∀ m : List ℤ, (∀ x ∈ m, 0 ≤ x) → 0 ≤ m.sum := fun m hm => List.sum_nonneg hm
  have hdrop0 : 0 ≤ (l.drop (i + 1)).sum :=
    hnn _ (fun x hx => (h0 x (List.mem_of_mem_drop hx)).1)
  by_cases hB : l[i] ≤ B
  · linarith
  · -- every entry ≤ B lies after position i
    have htake : (l.take (i + 1)).filter (· ≤ B) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_take] at hj
      rw [List.getElem_take]
      have hji : j ≤ i := by omega
      have : l[j] ≥ l[i] := by
        rcases Nat.lt_or_eq_of_le hji with hlt | heq
        · exact List.pairwise_iff_getElem.1 hs j i (by omega) h hlt
        · subst heq; exact le_rfl
      simp only [decide_eq_true_eq]; linarith
    have hsplit : (l.filter (· ≤ B)).sum ≤ (l.drop (i + 1)).sum := by
      conv_lhs => rw [← List.take_append_drop (i + 1) l]
      rw [List.filter_append, htake, List.nil_append]
      have key : ∀ m : List ℤ, (∀ x ∈ m, 0 ≤ x) → (m.filter (· ≤ B)).sum ≤ m.sum := by
        intro m hm
        induction m with
        | nil => simp
        | cons x m ih =>
            have hx := hm x List.mem_cons_self
            have ih' := ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
            simp only [List.filter_cons, List.sum_cons]
            split_ifs <;> (try simp only [List.sum_cons]) <;> linarith
      exact key _ (fun x hx => (h0 x (List.mem_of_mem_drop hx)).1)
    have := (h0 l[i] (List.getElem_mem h)).2
    linarith

/-- sort blocks by decreasing `|D|` -/
def sortByD (F : List Block) : List Block :=
  F.mergeSort fun a b => decide (|wsum 0 b| ≤ |wsum 0 a|)

theorem sortByD_spec (F : List Block) : (sortByD F).Perm F ∧
    ((sortByD F).map fun b => |wsum 0 b|).Pairwise (· ≥ ·) := by
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  have h := List.pairwise_mergeSort (le := fun a b : Block => decide (|wsum 0 b| ≤ |wsum 0 a|))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; linarith)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) F
  rw [List.pairwise_map]
  exact h.imp (fun hab => by simpa using hab)

/-- **`solution_of_inventory` with `F` in any order.** -/
theorem solution_of_inventory_unsorted (n : ℕ) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
    (pieces : List Piece)
    (huse : ∀ k ∈ oddCols (2 * n), 3 ≤ use k ∧ start k + use k ≤ height (2 * n) k)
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
    (hvalid : ∀ p ∈ pieces, p.Valid) (hexc : (pieces.map Piece.excess).sum = 0)
    (F Qa : List Block) (xs : List ℕ) (hsplit : (F ++ Qa).Perm (T3 ++ T5 ++ T6 ++ Q))
    (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Qa) (hK : 2 ≤ xs.length)
    (M : ℤ) (hM : ∀ b ∈ F, |wsum 0 b| ≤ M)
    (hsmall : M ≤ 10 * xs.length +
      ((F.map fun b => |wsum 0 b|).filter (· ≤ 10 * (xs.length : ℤ))).sum)
    (hpar : Even (F.map (wsum 0)).sum) :
    Nonempty (Solution n) := by
  obtain ⟨hp, hs⟩ := sortByD_spec F
  set Fs := sortByD F
  refine solution_of_inventory n start use T3 T5 T6 Q pieces huse l3 l5 l6 l4 c3 c5 c6 hcount
    hnum hvalid hexc Fs Qa xs ((hp.append_right _).trans hsplit)
    (fun b hb => hF b (hp.subset hb)) hQ hK ?_ ?_
  · intro i h
    have hg := greedy_of_sorted (Fs.map fun b => |wsum 0 b|) hs (10 * xs.length) M
      (by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact ⟨abs_nonneg _, hM b (hp.subset hb)⟩)
      (by
        have e : ((Fs.map fun b => |wsum 0 b|).filter (· ≤ 10 * (xs.length : ℤ))).sum =
            ((F.map fun b => |wsum 0 b|).filter (· ≤ 10 * (xs.length : ℤ))).sum :=
          ((hp.map _).filter _).sum_eq
        rw [e]; exact hsmall)
      i (by simpa using h)
    simpa [List.map_drop] using hg
  · have e : (Fs.map (wsum 0)).sum = (F.map (wsum 0)).sum := (hp.map _).sum_eq
    rw [e]; exact hpar

end PowerProducts.TileFrame
