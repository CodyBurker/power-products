import LN.Counting

/-!
# FC — the frame theorem with an offset (Agent C, adjustment 6; in the library: agent LF)

**Credit: Agent C.** The three theorems of this file are copied verbatim from C's single file
`research/beautiful/c6/lean/C6Frame.lean` (branch `exp/adj6-c-uniform`); only the namespace is
changed (`PowerProducts.FC` instead of `PowerProducts.TileFrame`, so that C's file and this
library can coexist).

The verified frame (`LN/`) asks that the extra pieces have total 2-adic excess 0
(`solution_of_columns_balanced`, `solution_of_inventory`). The FREE COLUMN candidate puts leftover
exponents on the cells of column 1 (`crumbPiece`, excess `j·e`), so the pieces have a nonzero total
excess `E`. Here the frame theorems are re-proved with `E` as a fixed offset from which the scale
starts:

* `balance_blocks_offset`: `balance_blocks` started from `E`;
* `solution_of_columns_balanced_offset`, `solution_of_inventory_offset`: the two frame theorems
  with the hypotheses `|E| ≤ 10K + Σ|D|` and `Σ D + E` even instead of `E = 0`.

The proofs are those of `LN/Balance.lean`, `LN/Assemble.lean`, `LN/Inventory.lean` with the offset
threaded through (the verified files are not modified).
-/

namespace PowerProducts.FC

open PowerProducts PowerProducts.TileFrame

theorem balance_blocks_offset (bs : List (List (ℕ × Bool))) (xs : List ℕ) (E : ℤ)
    (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < bs.length), |wsum 0 bs[i]| ≤
      10 * xs.length + ((bs.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : |E| ≤ 10 * xs.length + (bs.map fun b => |wsum 0 b|).sum)
    (hpar : Even ((bs.map (wsum 0)).sum + E)) :
    ∃ bs' qs, List.Forall₂ FlipOf bs bs' ∧ List.Forall₂ (fun x q => q ∈ apOrders x) xs qs ∧
      (bs'.map (wsum 0)).sum + (qs.map (wsum 0)).sum + E = 0 := by
  set l := bs.map fun b => |wsum 0 b|
  have hl : ∀ i (h : i < l.length), 0 ≤ l[i] ∧ l[i] ≤ (10 * xs.length : ℤ) + (l.drop (i + 1)).sum := by
    intro i h
    have h' : i < bs.length := by simpa [l] using h
    refine ⟨by simp [l], ?_⟩
    have := hg i h'
    simpa [l, List.map_drop] using this
  obtain ⟨s, hs1, hs2, hs3⟩ := greedy (10 * xs.length) l hl E hE
  obtain ⟨bs', hf, hsum⟩ := orient bs s (by simpa [l] using hs1) hs2
  set t := E + (bs'.map (wsum 0)).sum
  have hte : Even t := by
    have := even_sub_of_flips hf
    obtain ⟨a, ha⟩ := this; obtain ⟨c, hc⟩ := hpar
    exact ⟨a + c, by simp only [t]; linarith⟩
  have htb : |-t| ≤ 10 * (xs.length : ℤ) := by
    rw [abs_neg]; simpa [t, hsum, l] using hs3
  obtain ⟨cs, hcl, hcc, hcs⟩ := bank xs.length hK (-t) hte.neg (by simpa using htb)
  have key : ∀ (xs : List ℕ) (cs : List ℤ), cs.length = xs.length → (∀ z ∈ cs, coin z) →
      ∃ qs, List.Forall₂ (fun x q => q ∈ apOrders x) xs qs ∧ (qs.map (wsum 0)).sum = cs.sum := by
    intro xs
    induction xs with
    | nil => intro cs h _; cases cs with
      | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
      | cons _ _ => simp at h
    | cons x xs ih =>
      intro cs h hc
      cases cs with
      | nil => simp at h
      | cons z cs =>
        obtain ⟨qs, hq, hqs⟩ := ih cs (by simpa using h) (fun w hw => hc w (List.mem_cons_of_mem _ hw))
        obtain ⟨q, hq1, hq2⟩ := apOrders_D x z (hc z List.mem_cons_self)
        exact ⟨q :: qs, List.Forall₂.cons hq1 hq, by simp [hq2, hqs]⟩
  obtain ⟨qs, hq, hqs⟩ := key xs cs hcl hcc
  exact ⟨bs', qs, hf, hq, by rw [hqs, hcs]; simp only [t]; ring⟩

/-- **Frame theorem, column form, with an offset.** As `solution_of_columns_balanced`, but the
pieces may have a nonzero total excess `E`, with `|E| ≤ 10K + Σ|D|` and `Σ D + E` even. -/
theorem solution_of_columns_balanced_offset (n : ℕ) (start : ℕ → ℕ)
    (blocks : ℕ → List (List (ℕ × Bool))) (pieces : List Piece)
    (hfit : ∀ k ∈ oddCols (2 * n), start k + blocksLen (blocks k) ≤ height (2 * n) k)
    (hnum : (pieces.flatMap Piece.cells ++
        ((oddCols (2 * n)).flatMap blocks).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncovered (2 * n) start blocks ++ frameExps (2 * n)))
    (hne : ∀ k ∈ oddCols (2 * n), ∀ b ∈ blocks k, b ≠ [])
    (hvalid : ∀ p ∈ pieces, p.Valid)
    (F Q : List (List (ℕ × Bool))) (xs : List ℕ)
    (hsplit : (F ++ Q).Perm ((oddCols (2 * n)).flatMap blocks))
    (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Q) (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < F.length), |wsum 0 F[i]| ≤
      10 * xs.length + ((F.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : |(pieces.map Piece.excess).sum| ≤
      10 * xs.length + (F.map fun b => |wsum 0 b|).sum)
    (hpar : Even ((F.map (wsum 0)).sum + (pieces.map Piece.excess).sum)) :
    Nonempty (Solution n) := by
  obtain ⟨bs', qs, hf, hq, hsum⟩ :=
    balance_blocks_offset F xs (pieces.map Piece.excess).sum hK hg hE hpar
  have hrelF : List.Forall₂ Rel F bs' := by
    clear hsplit hg hpar hsum hq hE
    induction hf with
    | nil => exact List.Forall₂.nil
    | cons h _ ih =>
        exact List.Forall₂.cons (rel_of_flipOf (hF _ List.mem_cons_self) h)
          (ih (fun b hb => hF b (List.mem_cons_of_mem _ hb)))
  refine solution_of_columns_choice n start blocks pieces hfit hnum hne hvalid (F ++ Q) (bs' ++ qs)
    hsplit (List.rel_append hrelF (forall₂_rel_quads hQ hq)) ?_
  rw [List.map_append, List.sum_append]; exact hsum

/-- **Frame theorem, inventory form, with an offset.** -/
theorem solution_of_inventory_offset (n : ℕ) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
    (pieces : List Piece)
    -- columns: usable heights
    (huse : ∀ k ∈ oddCols (2 * n), 3 ≤ use k ∧ start k + use k ≤ height (2 * n) k)
    -- the inventory: sizes and class counts
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount use (oddCols (2 * n)) 3)
    (c5 : T5.length = classCount use (oddCols (2 * n)) 1)
    (c6 : T6.length = classCount use (oddCols (2 * n)) 2)
    -- board count (independent of the tiles)
    (hcount : (frameBases (2 * n)).length + (pieces.flatMap Piece.cells).length +
        (pieces.flatMap Piece.exps).length =
        2 * (uncoveredU (2 * n) start use).length + (frameExps (2 * n)).length)
    -- exponents exactly once
    (hnum : (pieces.flatMap Piece.cells ++ (T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncoveredU (2 * n) start use ++ frameExps (2 * n)))
    (hvalid : ∀ p ∈ pieces, p.Valid)
    -- balance
    (F Qa : List Block) (xs : List ℕ) (hsplit : (F ++ Qa).Perm (T3 ++ T5 ++ T6 ++ Q))
    (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Qa) (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < F.length), |wsum 0 F[i]| ≤
      10 * xs.length + ((F.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    -- the pieces' total excess is a fixed offset of the scale
    (hE : |(pieces.map Piece.excess).sum| ≤
      10 * xs.length + (F.map fun b => |wsum 0 b|).sum)
    (hpar : Even ((F.map (wsum 0)).sum + (pieces.map Piece.excess).sum)) :
    Nonempty (Solution n) := by
  -- the number of quads is forced by the board count
  have hsumU : (((oddCols (2 * n)).map fun k =>
      (uncoveredCol (2 * n) k (start k) (use k)).length).sum) +
      ((oddCols (2 * n)).map use).sum = ((oddCols (2 * n)).map (height (2 * n))).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [length_uncoveredCol]
    have := huse k hk
    omega
  have hlenU : (uncoveredU (2 * n) start use).length =
      ((oddCols (2 * n)).map fun k => (uncoveredCol (2 * n) k (start k) (use k)).length).sum := by
    simp [uncoveredU, List.length_flatMap]
  have hB := card_frameBases (2 * n)
  have hS := sum_use use (oddCols (2 * n)) (fun k hk => (huse k hk).1)
  have hI := blocksLen_inventory T3 T5 T6 Q l3 l5 l6 l4
  have hn := hnum.length_eq
  simp only [List.length_append, length_flatMap_fst] at hn
  have hq : Q.length = quadSum use (oddCols (2 * n)) := by omega
  -- assign
  obtain ⟨hlen, hperm⟩ := assign_spec use (oddCols (2 * n)) T3 T5 T6 Q
    (List.Nodup.filter _ List.nodup_range') (fun k hk => (huse k hk).1) l3 l5 l6 l4 c3 c5 c6 hq
  have hunc : uncovered (2 * n) start (assign use (oddCols (2 * n)) T3 T5 T6 Q) =
      uncoveredU (2 * n) start use := by
    unfold uncovered uncoveredU
    refine List.flatMap_congr ?_
    intro k hk
    rw [hlen k hk]
  refine solution_of_columns_balanced_offset n start (assign use (oddCols (2 * n)) T3 T5 T6 Q) pieces
    ?_ ?_ ?_ hvalid F Qa xs (hsplit.trans hperm.symm) hF hQ hK hg hE hpar
  · intro k hk; rw [hlen k hk]; exact (huse k hk).2
  · rw [hunc]
    have hp := (hperm.flatMap_right (List.map Prod.fst))
    rw [List.perm_iff_count] at hp hnum ⊢
    intro a
    have h1 := hp a; have h2 := hnum a
    simp only [List.count_append] at h1 h2 ⊢
    omega
  · intro k hk b hb hnil
    have := hperm.subset (List.mem_flatMap.2 ⟨k, hk, hb⟩)
    subst hnil
    simp only [List.mem_append] at this
    rcases this with ((h | h) | h) | h
    · exact absurd (l3 _ h) (by simp)
    · exact absurd (l5 _ h) (by simp)
    · exact absurd (l6 _ h) (by simp)
    · exact absurd (l4 _ h) (by simp)

end PowerProducts.FC
