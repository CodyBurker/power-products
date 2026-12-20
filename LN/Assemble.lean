import LN.Balance

/-!
# Assembly: canonical blocks, chosen orders (agent LN)

`solution_of_columns_choice`: the column form of the frame theorem in which the hypotheses on
the cells and exponents are proved for *canonical* blocks, and the balance is proved for *any*
re-ordering/re-signing of them (`Rel b b'`: same length, same exponents up to order, sum 0),
listed in any order (`P` is a permutation of all canonical blocks). This is the shape in which
`balance_blocks` (flips of the fixed tiles, orders of the AP quads) plugs in:
`FlipOf` and `apOrders` both give `Rel` (`rel_of_flipOf`, `rel_of_apOrders`).
-/

namespace PowerProducts.TileFrame

open PowerProducts

/-- `b'` is a re-ordering/re-signing of `b` that is still a tile -/
def Rel (b b' : List (ℕ × Bool)) : Prop :=
  b'.length = b.length ∧ (b'.map Prod.fst).Perm (b.map Prod.fst) ∧ ssum b' = 0

theorem rel_of_flipOf {b b' : List (ℕ × Bool)} (h0 : ssum b = 0) (h : FlipOf b b') : Rel b b' := by
  rcases h with rfl | rfl
  · exact ⟨rfl, List.Perm.refl _, h0⟩
  · exact ⟨length_flipB b, by rw [exps_flipB], by rw [ssum_flipB, h0]; simp⟩

theorem rel_of_apOrders {b q : List (ℕ × Bool)} {x : ℕ} (hb : b.length = 4)
    (hbx : (b.map Prod.fst).Perm [x, x + 2, x + 4, x + 6]) (hq : q ∈ apOrders x) : Rel b q := by
  obtain ⟨h1, h2, h3⟩ := apOrders_spec x q hq
  exact ⟨by rw [h2, hb], h3.trans hbx.symm, h1⟩

theorem forall₂_to_fun : ∀ {P L' : List (List (ℕ × Bool))}, List.Forall₂ Rel P L' → P.Nodup →
    ∃ φ : List (ℕ × Bool) → List (ℕ × Bool), (∀ b ∈ P, Rel b (φ b)) ∧ P.map φ = L'
  | _, _, List.Forall₂.nil, _ => ⟨id, by simp, rfl⟩
  | b :: P, b' :: L', List.Forall₂.cons h hf, hnd => by
      obtain ⟨φ, h1, h2⟩ := forall₂_to_fun hf (List.nodup_cons.1 hnd).2
      have hb : b ∉ P := (List.nodup_cons.1 hnd).1
      refine ⟨fun c => if c = b then b' else φ c, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · simpa using h
        · have : c ≠ b := fun e => hb (e ▸ hc)
          simpa [this] using h1 c hc
      · simp only [List.map_cons, ite_true]
        congr 1
        rw [← h2]
        apply List.map_congr_left
        intro c hc
        have : c ≠ b := fun e => hb (e ▸ hc)
        simp [this]

theorem nodup_of_flatMap {L : List (List (ℕ × Bool))} (h : (L.flatMap (List.map Prod.fst)).Nodup)
    (hne : ∀ b ∈ L, b ≠ []) : L.Nodup := by
  rw [List.nodup_flatMap] at h
  refine h.2.imp_of_mem ?_
  intro a b ha _ hd hab
  subst hab
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hne a ha)
  exact hd (List.mem_map_of_mem hx) (List.mem_map_of_mem hx)

/-- **Column form with chosen orders.** As `solution_of_columns`, but the exponent hypothesis
`hnum` is about canonical blocks, and the balance is about chosen versions `L'` of them
(in any order `P`). -/
theorem solution_of_columns_choice (n : ℕ) (start : ℕ → ℕ) (blocks : ℕ → List (List (ℕ × Bool)))
    (pieces : List Piece)
    (hfit : ∀ k ∈ oddCols (2 * n), start k + blocksLen (blocks k) ≤ height (2 * n) k)
    (hnum : (pieces.flatMap Piece.cells ++
        ((oddCols (2 * n)).flatMap blocks).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncovered (2 * n) start blocks ++ frameExps (2 * n)))
    (hne : ∀ k ∈ oddCols (2 * n), ∀ b ∈ blocks k, b ≠ [])
    (hvalid : ∀ p ∈ pieces, p.Valid)
    (P L' : List (List (ℕ × Bool))) (hP : P.Perm ((oddCols (2 * n)).flatMap blocks))
    (hrel : List.Forall₂ Rel P L')
    (hbal : (L'.map (wsum 0)).sum + (pieces.map Piece.excess).sum = 0) :
    Nonempty (Solution n) := by
  set N := 2 * n
  set flat := (oddCols N).flatMap blocks
  -- the canonical blocks are distinct
  have hcells := colTiles_cells N start blocks hfit
  have hnd : (flat.flatMap (List.map Prod.fst)).Nodup := by
    have h1 : ((colTiles N start blocks).flatMap Tile.cells ++ (pieces.flatMap Piece.cells ++
        flat.flatMap (List.map Prod.fst) ++ pieces.flatMap Piece.exps)).Perm
        (List.range' 1 N) := by
      refine List.Perm.trans ?_ (bases_exps_perm N)
      rw [List.perm_iff_count] at hcells hnum ⊢
      intro a
      have := hcells a; have := hnum a
      simp only [List.count_append] at *
      omega
    have h2 := (h1.nodup_iff.2 List.nodup_range').sublist
      ((List.sublist_append_right _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)))
    exact h2
  have hflat : flat.Nodup := nodup_of_flatMap hnd (by
    intro b hb
    obtain ⟨k, hk, hb⟩ := List.mem_flatMap.1 hb
    exact hne k hk b hb)
  obtain ⟨φ, hφ, hmap⟩ := forall₂_to_fun hrel (hP.nodup_iff.2 hflat)
  have hφ' : ∀ k ∈ oddCols N, ∀ b ∈ blocks k, Rel b (φ b) := fun k hk b hb =>
    hφ b (hP.symm.subset (List.mem_flatMap.2 ⟨k, hk, hb⟩))
  have hlen : ∀ k ∈ oddCols N, blocksLen ((blocks k).map φ) = blocksLen (blocks k) := by
    intro k hk
    simp only [blocksLen, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b hb
    exact (hφ' k hk b hb).1
  have hunc : uncovered N start (fun k => (blocks k).map φ) = uncovered N start blocks := by
    unfold uncovered
    refine List.flatMap_congr ?_
    intro k hk
    rw [hlen k hk]
  have hflat' : (oddCols N).flatMap (fun k => (blocks k).map φ) = flat.map φ := by
    simp [flat, List.map_flatMap]
  refine solution_of_columns n start (fun k => (blocks k).map φ) pieces ?_ ?_ ?_ hvalid ?_
  · intro k hk; rw [hlen k hk]; exact hfit k hk
  · have e : frameExps (2 * n) = frameExps N := rfl
    rw [hunc, hflat', e]
    have hperm : ((flat.map φ).flatMap (List.map Prod.fst)).Perm (flat.flatMap (List.map Prod.fst)) := by
      rw [List.flatMap_map]
      refine List.Perm.flatMap_left _ ?_
      intro b hb
      exact (hφ b (hP.symm.subset hb)).2.1
    rw [List.perm_iff_count] at hperm hnum ⊢
    intro a
    have := hperm a; have := hnum a
    simp only [List.count_append] at *
    omega
  · intro k hk b' hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact (hφ' k hk b hb).2.2
  · rw [hflat']
    rw [← hmap] at hbal
    have := ((hP.map φ).map (wsum 0)).sum_eq
    rw [← this]
    exact hbal

/-- AP quad shape: canonical quad block `b` for the start `x` -/
def IsAPQuad (x : ℕ) (b : List (ℕ × Bool)) : Prop :=
  b.length = 4 ∧ (b.map Prod.fst).Perm [x, x + 2, x + 4, x + 6]

theorem forall₂_rel_quads : ∀ {xs : List ℕ} {Q qs : List (List (ℕ × Bool))},
    List.Forall₂ IsAPQuad xs Q → List.Forall₂ (fun x q => q ∈ apOrders x) xs qs →
    List.Forall₂ Rel Q qs
  | _, _, _, List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _ :: _, _ :: _, _ :: _, List.Forall₂.cons h1 h2, List.Forall₂.cons h3 h4 =>
      List.Forall₂.cons (rel_of_apOrders h1.1 h1.2 h3) (forall₂_rel_quads h2 h4)

/-- **The frame theorem with layers C and L discharged** (the target shape for TILING v3).
Canonical blocks per column (`hfit`, `hnum`, `hne`: layer T and C), extra pieces with total
excess 0, and a split of all blocks (up to order) into fixed zero-sum tiles `F` and `K ≥ 2` AP
quads (`xs`, `Q`); `F` is in greedy order for the bound `10K`, and `Σ D(F)` is even. -/
theorem solution_of_columns_balanced (n : ℕ) (start : ℕ → ℕ)
    (blocks : ℕ → List (List (ℕ × Bool))) (pieces : List Piece)
    (hfit : ∀ k ∈ oddCols (2 * n), start k + blocksLen (blocks k) ≤ height (2 * n) k)
    (hnum : (pieces.flatMap Piece.cells ++
        ((oddCols (2 * n)).flatMap blocks).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncovered (2 * n) start blocks ++ frameExps (2 * n)))
    (hne : ∀ k ∈ oddCols (2 * n), ∀ b ∈ blocks k, b ≠ [])
    (hvalid : ∀ p ∈ pieces, p.Valid) (hexc : (pieces.map Piece.excess).sum = 0)
    (F Q : List (List (ℕ × Bool))) (xs : List ℕ)
    (hsplit : (F ++ Q).Perm ((oddCols (2 * n)).flatMap blocks))
    (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Q) (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < F.length), |wsum 0 F[i]| ≤
      10 * xs.length + ((F.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hpar : Even (F.map (wsum 0)).sum) :
    Nonempty (Solution n) := by
  obtain ⟨bs', qs, hf, hq, hsum⟩ := balance_blocks F xs hK hg hpar
  have hrelF : List.Forall₂ Rel F bs' := by
    clear hsplit hg hpar hsum hq
    induction hf with
    | nil => exact List.Forall₂.nil
    | cons h _ ih =>
        exact List.Forall₂.cons (rel_of_flipOf (hF _ List.mem_cons_self) h)
          (ih (fun b hb => hF b (List.mem_cons_of_mem _ hb)))
  refine solution_of_columns_choice n start blocks pieces hfit hnum hne hvalid (F ++ Q) (bs' ++ qs)
    hsplit (List.rel_append hrelF (forall₂_rel_quads hQ hq)) ?_
  rw [hexc, List.map_append, List.sum_append, hsum]; simp

end PowerProducts.TileFrame
