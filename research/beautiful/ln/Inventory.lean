import LN.Assemble

/-!
# The inventory form of the frame theorem (agent LN)

The user gives the tiles as ONE inventory — lists of triples `T3`, fives `T5`, sixes `T6`, quads
`Q` — and, per column `k`, a start level `start k` and a usable height `use k ≥ 3`. No column
assignment: `assign` puts on column `k` one head tile chosen by `use k mod 4` (none, five, six,
triple for `0, 1, 2, 3`) and then quads (TILING v3 §6).

Hypotheses of `solution_of_inventory`:
* class counts: `#T5, #T6, #T3` = number of columns with `use ≡ 1, 2, 3 (mod 4)`;
* `hcount`: a pure board count (bases vs exponents, uncovered cells, pieces; independent of the
  tiles). The number of quads is **derived** from it and `hnum` (`quads_count`), not assumed;
* `hnum`: the exponents of the inventory and the pieces are exactly the exponents of the board
  plus the uncovered cells;
* the balance hypotheses of `solution_of_columns_balanced`.
-/

namespace PowerProducts.TileFrame

open PowerProducts

abbrev Block := List (ℕ × Bool)

/-! ## Assignment -/

/-- head tile and the remaining triples, fives, sixes for a column of usable height `L` -/
def headOf (L : ℕ) (T3 T5 T6 : List Block) : List Block × List Block × List Block × List Block :=
  if L % 4 = 0 then ([], T3, T5, T6)
  else if L % 4 = 1 then (T5.take 1, T3, T5.drop 1, T6)
  else if L % 4 = 2 then (T6.take 1, T3, T5, T6.drop 1)
  else (T3.take 1, T3.drop 1, T5, T6)

/-- number of quads of a column of usable height `L` -/
def quadsOf (L : ℕ) : ℕ := (L - headLen L) / 4

/-- assign the inventory to the columns `ks`, in order -/
def assign (use : ℕ → ℕ) : List ℕ → List Block → List Block → List Block → List Block →
    ℕ → List Block
  | [], _, _, _, _ => fun _ => []
  | k :: ks, T3, T5, T6, Q =>
      fun j => if j = k then (headOf (use k) T3 T5 T6).1 ++ Q.take (quadsOf (use k))
        else assign use ks (headOf (use k) T3 T5 T6).2.1 (headOf (use k) T3 T5 T6).2.2.1
          (headOf (use k) T3 T5 T6).2.2.2 (Q.drop (quadsOf (use k))) j

/-- number of columns among `ks` whose usable height is `≡ r (mod 4)` -/
def classCount (use : ℕ → ℕ) (ks : List ℕ) (r : ℕ) : ℕ := ks.countP fun k => use k % 4 = r

def quadSum (use : ℕ → ℕ) (ks : List ℕ) : ℕ := (ks.map fun k => quadsOf (use k)).sum

theorem blocksLen_append (a b : List Block) : blocksLen (a ++ b) = blocksLen a + blocksLen b := by
  simp [blocksLen]

theorem blocksLen_const {c : ℕ} : ∀ {l : List Block}, (∀ b ∈ l, b.length = c) →
    blocksLen l = c * l.length
  | [], _ => by simp [blocksLen]
  | b :: l, h => by
      have ih := blocksLen_const (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [blocksLen, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [ih, h b List.mem_cons_self]; ring

theorem use_eq (L : ℕ) (hL : 3 ≤ L) : L = headLen L + 4 * quadsOf L := by
  have := packing L hL
  unfold quadsOf; omega

theorem headLen_cases (L : ℕ) : (L % 4 = 0 ∧ headLen L = 0) ∨ (L % 4 = 1 ∧ headLen L = 5) ∨
    (L % 4 = 2 ∧ headLen L = 6) ∨ (L % 4 = 3 ∧ headLen L = 3) := by
  unfold headLen
  have : L % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : L % 4 <;> simp

theorem classCount_cons (use : ℕ → ℕ) (k : ℕ) (ks : List ℕ) (r : ℕ) :
    classCount use (k :: ks) r = classCount use ks r + if use k % 4 = r then 1 else 0 := by
  simp [classCount, List.countP_cons]

/-- **Assignment lemma.** -/
theorem assign_spec (use : ℕ → ℕ) : ∀ (ks : List ℕ) (T3 T5 T6 Q : List Block), ks.Nodup →
    (∀ k ∈ ks, 3 ≤ use k) →
    (∀ b ∈ T3, b.length = 3) → (∀ b ∈ T5, b.length = 5) → (∀ b ∈ T6, b.length = 6) →
    (∀ b ∈ Q, b.length = 4) →
    T3.length = classCount use ks 3 → T5.length = classCount use ks 1 →
    T6.length = classCount use ks 2 → Q.length = quadSum use ks →
    (∀ k ∈ ks, blocksLen (assign use ks T3 T5 T6 Q k) = use k) ∧
      (ks.flatMap (assign use ks T3 T5 T6 Q)).Perm (T3 ++ T5 ++ T6 ++ Q)
  | [], T3, T5, T6, Q, _, _, _, _, _, _, h3, h5, h6, hq => by
      simp only [classCount, quadSum, List.countP_nil, List.map_nil, List.sum_nil,
        List.length_eq_zero_iff] at h3 h5 h6 hq
      subst h3 h5 h6 hq
      simp [assign]
  | k :: ks, T3, T5, T6, Q, hnd, huse, l3, l5, l6, l4, h3, h5, h6, hq => by
      have hk : k ∉ ks := (List.nodup_cons.1 hnd).1
      have hnd' := (List.nodup_cons.1 hnd).2
      have huse' : ∀ j ∈ ks, 3 ≤ use j := fun j hj => huse j (List.mem_cons_of_mem _ hj)
      have hL := use_eq (use k) (huse k List.mem_cons_self)
      set qn := quadsOf (use k)
      have hqlen : Q.length = qn + quadSum use ks := by
        simpa [quadSum, List.map_cons, List.sum_cons] using hq
      have htake : (Q.take qn).length = qn := by simp [List.length_take]; omega
      have hdrop : (Q.drop qn).length = quadSum use ks := by simp; omega
      have l4t : ∀ b ∈ Q.take qn, b.length = 4 := fun b hb => l4 b (List.mem_of_mem_take hb)
      have l4d : ∀ b ∈ Q.drop qn, b.length = 4 := fun b hb => l4 b (List.mem_of_mem_drop hb)
      have hrest : ∀ j ∈ ks, assign use (k :: ks) T3 T5 T6 Q j =
          assign use ks (headOf (use k) T3 T5 T6).2.1 (headOf (use k) T3 T5 T6).2.2.1
            (headOf (use k) T3 T5 T6).2.2.2 (Q.drop qn) j := by
        intro j hj
        have : j ≠ k := fun e => hk (e ▸ hj)
        simp [assign, this, qn]
      have hself : assign use (k :: ks) T3 T5 T6 Q k =
          (headOf (use k) T3 T5 T6).1 ++ Q.take qn := by simp [assign, qn]
      rw [classCount_cons] at h3 h5 h6
      rcases headLen_cases (use k) with ⟨hr, hh⟩ | ⟨hr, hh⟩ | ⟨hr, hh⟩ | ⟨hr, hh⟩
      · -- no head
        have hH : headOf (use k) T3 T5 T6 = ([], T3, T5, T6) := by simp [headOf, hr]
        rw [hH] at hrest hself
        simp only [hr] at h3 h5 h6
        norm_num at h3 h5 h6
        obtain ⟨ih1, ih2⟩ := assign_spec use ks T3 T5 T6 (Q.drop qn) hnd' huse' l3 l5 l6 l4d
          (by omega) (by omega) (by omega) hdrop
        refine ⟨?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · rw [hself, List.nil_append, blocksLen_const l4t, htake]; omega
          · rw [hrest j hj]; exact ih1 j hj
        · rw [List.flatMap_cons, hself, List.flatMap_congr hrest]
          have := (ih2.append_left ([] ++ Q.take qn))
          refine this.trans ?_
          rw [List.perm_iff_count]; intro a
          conv_rhs => rw [← List.take_append_drop qn Q]
          simp only [List.count_append, List.nil_append]; omega
      · -- a five
        obtain ⟨b, T5', rfl⟩ : ∃ b T5', T5 = b :: T5' := by
          cases T5 with
          | nil => simp [hr] at h5
          | cons b T5' => exact ⟨b, T5', rfl⟩
        have hH : headOf (use k) T3 (b :: T5') T6 = ([b], T3, T5', T6) := by simp [headOf, hr]
        rw [hH] at hrest hself
        simp only [hr] at h3 h5 h6
        norm_num at h3 h5 h6
        obtain ⟨ih1, ih2⟩ := assign_spec use ks T3 T5' T6 (Q.drop qn) hnd' huse' l3
          (fun x hx => l5 x (List.mem_cons_of_mem _ hx)) l6 l4d (by omega) (by omega) (by omega) hdrop
        refine ⟨?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · rw [hself, blocksLen_append, blocksLen_const l4t, htake]
            simp only [blocksLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              l5 b List.mem_cons_self]
            omega
          · rw [hrest j hj]; exact ih1 j hj
        · rw [List.flatMap_cons, hself, List.flatMap_congr hrest]
          refine (ih2.append_left ([b] ++ Q.take qn)).trans ?_
          rw [List.perm_iff_count]; intro a
          conv_rhs => rw [← List.take_append_drop qn Q]
          simp only [List.count_append, List.count_cons, List.count_nil]
          omega
      · -- a six
        obtain ⟨b, T6', rfl⟩ : ∃ b T6', T6 = b :: T6' := by
          cases T6 with
          | nil => simp [hr] at h6
          | cons b T6' => exact ⟨b, T6', rfl⟩
        have hH : headOf (use k) T3 T5 (b :: T6') = ([b], T3, T5, T6') := by simp [headOf, hr]
        rw [hH] at hrest hself
        simp only [hr] at h3 h5 h6
        norm_num at h3 h5 h6
        obtain ⟨ih1, ih2⟩ := assign_spec use ks T3 T5 T6' (Q.drop qn) hnd' huse' l3 l5
          (fun x hx => l6 x (List.mem_cons_of_mem _ hx)) l4d (by omega) (by omega) (by omega) hdrop
        refine ⟨?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · rw [hself, blocksLen_append, blocksLen_const l4t, htake]
            simp only [blocksLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              l6 b List.mem_cons_self]
            omega
          · rw [hrest j hj]; exact ih1 j hj
        · rw [List.flatMap_cons, hself, List.flatMap_congr hrest]
          refine (ih2.append_left ([b] ++ Q.take qn)).trans ?_
          rw [List.perm_iff_count]; intro a
          conv_rhs => rw [← List.take_append_drop qn Q]
          simp only [List.count_append, List.count_cons, List.count_nil]
          omega
      · -- a triple
        obtain ⟨b, T3', rfl⟩ : ∃ b T3', T3 = b :: T3' := by
          cases T3 with
          | nil => simp [hr] at h3
          | cons b T3' => exact ⟨b, T3', rfl⟩
        have hH : headOf (use k) (b :: T3') T5 T6 = ([b], T3', T5, T6) := by
          simp [headOf, hr]
        rw [hH] at hrest hself
        simp only [hr] at h3 h5 h6
        norm_num at h3 h5 h6
        obtain ⟨ih1, ih2⟩ := assign_spec use ks T3' T5 T6 (Q.drop qn) hnd' huse'
          (fun x hx => l3 x (List.mem_cons_of_mem _ hx)) l5 l6 l4d (by omega) (by omega) (by omega) hdrop
        refine ⟨?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · rw [hself, blocksLen_append, blocksLen_const l4t, htake]
            simp only [blocksLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              l3 b List.mem_cons_self]
            omega
          · rw [hrest j hj]; exact ih1 j hj
        · rw [List.flatMap_cons, hself, List.flatMap_congr hrest]
          refine (ih2.append_left ([b] ++ Q.take qn)).trans ?_
          rw [List.perm_iff_count]; intro a
          conv_rhs => rw [← List.take_append_drop qn Q]
          simp only [List.count_append, List.count_cons, List.count_nil]
          omega

/-! ## Counting -/

/-- the cells left uncovered when column `k` uses the levels `start k, …, start k + use k − 1` -/
def uncoveredU (N : ℕ) (start use : ℕ → ℕ) : List ℕ :=
  (oddCols N).flatMap fun k => uncoveredCol N k (start k) (use k)

theorem length_uncoveredCol (N k s ℓ : ℕ) :
    (uncoveredCol N k s ℓ).length = s + (height N k - s - ℓ) := by
  simp [uncoveredCol]

theorem card_frameBases (N : ℕ) : (frameBases N).length = ((oddCols N).map (height N)).sum := by
  rw [← (columns_perm N).length_eq, List.length_flatMap]
  simp [column]

/-- usable heights add up to `3·#triples + 5·#fives + 6·#sixes + 4·#quads` -/
theorem sum_use (use : ℕ → ℕ) : ∀ ks : List ℕ, (∀ k ∈ ks, 3 ≤ use k) →
    (ks.map use).sum = 3 * classCount use ks 3 + 5 * classCount use ks 1 +
      6 * classCount use ks 2 + 4 * quadSum use ks
  | [], _ => by simp [classCount, quadSum]
  | k :: ks, h => by
      have ih := sum_use use ks (fun j hj => h j (List.mem_cons_of_mem _ hj))
      have hL := use_eq (use k) (h k List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons, classCount_cons, quadSum] at ih ⊢
      rcases headLen_cases (use k) with ⟨hr, hh⟩ | ⟨hr, hh⟩ | ⟨hr, hh⟩ | ⟨hr, hh⟩ <;>
        simp only [hr] <;> norm_num <;> omega

/-- the inventory's cells -/
theorem blocksLen_inventory (T3 T5 T6 Q : List Block)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4) :
    blocksLen (T3 ++ T5 ++ T6 ++ Q) = 3 * T3.length + 5 * T5.length + 6 * T6.length + 4 * Q.length := by
  simp only [blocksLen_append, blocksLen_const l3, blocksLen_const l5, blocksLen_const l6,
    blocksLen_const l4]

theorem length_flatMap_fst (l : List Block) : (l.flatMap (List.map Prod.fst)).length = blocksLen l := by
  simp [List.length_flatMap, blocksLen]

/-! ## The inventory theorem -/

/-- **The frame theorem in inventory form.** -/
theorem solution_of_inventory (n : ℕ) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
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
    (hvalid : ∀ p ∈ pieces, p.Valid) (hexc : (pieces.map Piece.excess).sum = 0)
    -- balance
    (F Qa : List Block) (xs : List ℕ) (hsplit : (F ++ Qa).Perm (T3 ++ T5 ++ T6 ++ Q))
    (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Qa) (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < F.length), |wsum 0 F[i]| ≤
      10 * xs.length + ((F.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hpar : Even (F.map (wsum 0)).sum) :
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
  refine solution_of_columns_balanced n start (assign use (oddCols (2 * n)) T3 T5 T6 Q) pieces
    ?_ ?_ ?_ hvalid hexc F Qa xs (hsplit.trans hperm.symm) hF hQ hK hg hpar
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

end PowerProducts.TileFrame
