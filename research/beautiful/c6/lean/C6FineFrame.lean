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


/-! ## 2. The fine weight (Agent C's `fine_weight`, here for the pool `v − 3, v − 1, v, v + 1`) -/

/-- an exponent `e` alone on the cell `2^j`, on the right side -/
def crumbPiece' (j e : ℕ) : Piece := ⟨[], [(2 ^ j, e)], j * e, 0⟩

theorem crumbPiece'_valid (j e : ℕ) : (crumbPiece' j e).Valid := by
  simp [crumbPiece', Piece.Valid, ← pow_mul]

@[simp] theorem crumbPiece'_excess (j e : ℕ) : (crumbPiece' j e).excess = -((j : ℤ) * e) := by
  simp [crumbPiece', Piece.excess]

/-- (C6Fine.lean) every `|R| ≤ 11` is `±(a + 2b − 3c)`, `{a, b, c, d} = {−1, 0, 1, 3}` -/
theorem fine_offsets (R : ℤ) (hR : |R| ≤ 11) :
    ∃ a b c d : ℤ, [a, b, c, d].Perm [-1, 0, 1, 3] ∧
      (a + 2 * b - 3 * c = R ∨ a + 2 * b - 3 * c = -R) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  interval_cases R
  exacts [
    ⟨0, -1, 3, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 0, 3, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 3, -1, 1, by decide, Or.inr (by norm_num)⟩,
    ⟨-1, 1, 3, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 1, 3, -1, by decide, Or.inl (by norm_num)⟩,
    ⟨3, 0, -1, 1, by decide, Or.inr (by norm_num)⟩,
    ⟨0, -1, 1, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 0, 1, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 3, 1, -1, by decide, Or.inr (by norm_num)⟩,
    ⟨3, -1, 1, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨1, -1, 0, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨3, 0, 1, -1, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 1, 0, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 3, 1, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 3, 1, -1, by decide, Or.inl (by norm_num)⟩,
    ⟨1, 0, -1, 3, by decide, Or.inl (by norm_num)⟩,
    ⟨-1, 3, 0, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨3, 0, -1, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨1, 3, 0, -1, by decide, Or.inl (by norm_num)⟩,
    ⟨3, 1, -1, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨0, 3, -1, 1, by decide, Or.inl (by norm_num)⟩,
    ⟨1, 3, -1, 0, by decide, Or.inl (by norm_num)⟩,
    ⟨0, -1, 3, 1, by decide, Or.inr (by norm_num)⟩]

/-- the mirror pool `{−3, −1, 0, 1}` (whose odd members `v − 3, v − 1, v + 1` are `3, 5, 7 mod 8`
when `v ≡ 6 mod 8`, so never the square `p²`) has the same range -/
theorem fine_offsets' (R : ℤ) (hR : |R| ≤ 11) :
    ∃ a b c d : ℤ, [a, b, c, d].Perm [-3, -1, 0, 1] ∧
      (a + 2 * b - 3 * c = R ∨ a + 2 * b - 3 * c = -R) := by
  obtain ⟨a, b, c, d, hp, h⟩ := fine_offsets R hR
  refine ⟨-a, -b, -c, -d, ?_, ?_⟩
  · have := hp.map (fun x : ℤ => -x)
    simp only [List.map_cons, List.map_nil] at this
    exact this.trans (by decide)
  · rcases h with h | h
    · right; linarith
    · left; linarith

/-- the fine weight: `d` on the cell 1, `a, b` on the cells 2, 4 (left), `c` on the cell 8 (right) -/
def fineW (a b c d : ℕ) : List Piece :=
  [crumbPiece 0 d, crumbPiece 1 a, crumbPiece 2 b, crumbPiece' 3 c]

/-- its mirror image -/
def fineW' (a b c d : ℕ) : List Piece :=
  [crumbPiece' 0 d, crumbPiece' 1 a, crumbPiece' 2 b, crumbPiece 3 c]

theorem fineW_spec (a b c d : ℕ) :
    (fineW a b c d).flatMap Piece.cells = [2 ^ 0, 2 ^ 1, 2 ^ 2, 2 ^ 3] ∧
    (fineW a b c d).flatMap Piece.exps = [d, a, b, c] ∧ (∀ q ∈ fineW a b c d, q.Valid) ∧
    ((fineW a b c d).map Piece.excess).sum = (a : ℤ) + 2 * b - 3 * c := by
  refine ⟨by simp [fineW, crumbPiece, crumbPiece', Piece.cells],
    by simp [fineW, crumbPiece, crumbPiece', Piece.exps], ?_, by simp [fineW]; ring⟩
  intro q hq
  simp only [fineW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [crumbPiece_valid _ _, crumbPiece_valid _ _, crumbPiece_valid _ _, crumbPiece'_valid _ _]

theorem fineW'_spec (a b c d : ℕ) :
    (fineW' a b c d).flatMap Piece.cells = [2 ^ 0, 2 ^ 1, 2 ^ 2, 2 ^ 3] ∧
    (fineW' a b c d).flatMap Piece.exps = [d, a, b, c] ∧ (∀ q ∈ fineW' a b c d, q.Valid) ∧
    ((fineW' a b c d).map Piece.excess).sum = -((a : ℤ) + 2 * b - 3 * c) := by
  refine ⟨by simp [fineW', crumbPiece, crumbPiece', Piece.cells],
    by simp [fineW', crumbPiece, crumbPiece', Piece.exps], ?_, by simp [fineW']; ring⟩
  intro q hq
  simp only [fineW', List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [crumbPiece'_valid _ _, crumbPiece'_valid _ _, crumbPiece'_valid _ _, crumbPiece_valid _ _]

/-- **The fine weight pays any `|R| ≤ 11`**: four pieces on the cells 1, 2, 4, 8 with the
exponents `v − 3, v − 1, v, v + 1` (in some order) and total excess `−R`. -/
theorem fine_pays (v : ℕ) (hv : 3 ≤ v) (R : ℤ) (hR : |R| ≤ 11) :
    ∃ (fw : List Piece) (x : List ℕ), x.Perm [v - 3, v - 1, v, v + 1] ∧
      fw.flatMap Piece.cells = [2 ^ 0, 2 ^ 1, 2 ^ 2, 2 ^ 3] ∧ fw.flatMap Piece.exps = x ∧
      (∀ q ∈ fw, q.Valid) ∧ (fw.map Piece.excess).sum = -R := by
  obtain ⟨a, b, c, d, hp, h⟩ := fine_offsets' R hR
  have key : ∀ x : ℤ, x ∈ [a, b, c, d] → -3 ≤ x := by
    intro x hx
    have := hp.subset hx
    simp at this
    rcases this with rfl | rfl | rfl | rfl <;> norm_num
  have ha := key a (by simp); have hb := key b (by simp)
  have hc := key c (by simp); have hd := key d (by simp)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = v + a := ⟨((v : ℤ) + a).toNat, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = v + b := ⟨((v : ℤ) + b).toNat, by omega⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, (C : ℤ) = v + c := ⟨((v : ℤ) + c).toNat, by omega⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = v + d := ⟨((v : ℤ) + d).toNat, by omega⟩
  have hperm : [D, A, B, C].Perm [v - 3, v - 1, v, v + 1] := by
    have h1 := hp.map (fun x : ℤ => ((v : ℤ) + x).toNat)
    have e1 : ((v : ℤ) + -3).toNat = v - 3 := by omega
    have e2 : ((v : ℤ) + -1).toNat = v - 1 := by omega
    have e3 : ((v : ℤ) + 0).toNat = v := by omega
    have e4 : ((v : ℤ) + 1).toNat = v + 1 := by omega
    have f1 : ((v : ℤ) + a).toNat = A := by omega
    have f2 : ((v : ℤ) + b).toNat = B := by omega
    have f3 : ((v : ℤ) + c).toNat = C := by omega
    have f4 : ((v : ℤ) + d).toNat = D := by omega
    simp only [List.map_cons, List.map_nil, e1, e2, e3, e4, f1, f2, f3, f4] at h1
    exact List.Perm.trans (List.perm_append_comm (l₁ := [D]) (l₂ := [A, B, C])) h1
  by_cases h' : a + 2 * b - 3 * c = R
  · obtain ⟨h1, h2, h3, h4⟩ := fineW'_spec A B C D
    refine ⟨fineW' A B C D, [D, A, B, C], hperm, h1, h2, h3, ?_⟩
    rw [h4, hA, hB, hC]; linarith
  · have h2' : a + 2 * b - 3 * c = -R := by tauto
    obtain ⟨h1, h2, h3, h4⟩ := fineW_spec A B C D
    refine ⟨fineW A B C D, [D, A, B, C], hperm, h1, h2, h3, ?_⟩
    rw [h4, hA, hB, hC]; linarith

/-- (C6Fine.lean) the scale without a bank: stop at any residual `|·| ≤ c` -/
theorem balance_blocks_residual (bs : List (List (ℕ × Bool))) (c E : ℤ)
    (hg : ∀ i (h : i < bs.length), |wsum 0 bs[i]| ≤
      c + ((bs.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : |E| ≤ c + (bs.map fun b => |wsum 0 b|).sum) :
    ∃ bs', List.Forall₂ FlipOf bs bs' ∧ |E + (bs'.map (wsum 0)).sum| ≤ c := by
  set l := bs.map fun b => |wsum 0 b|
  have hl : ∀ i (h : i < l.length), 0 ≤ l[i] ∧ l[i] ≤ c + (l.drop (i + 1)).sum := by
    intro i h
    have h' : i < bs.length := by simpa [l] using h
    refine ⟨by simp [l], ?_⟩
    have := hg i h'
    simpa [l, List.map_drop] using this
  obtain ⟨s, hs1, hs2, hs3⟩ := greedy c l hl E hE
  obtain ⟨bs', hf, hsum⟩ := orient bs s (by simpa [l] using hs1) hs2
  exact ⟨bs', hf, by simpa [hsum, l] using hs3⟩


/-! ## 3. The board: the fine weight on 1, 2, 4, 8, the crumbs from the cell 16; column 1 may be
full. (FC's `Room`, `pack`, `uncovered_perm`, `board_count`, `hnum_of_exps`, `use_one_quads`, with
the `+ 3` of `Room.col1` removed.) -/

/-- room for `r` cells of column 1 (fine weight and crumbs) and the square at `p`; no cell of
column 1 has to be left for quads -/
structure RoomF (n r p : ℕ) : Prop where
  col1 : r + up n ≤ height (2 * n) 1
  podd : dn n = 1 → p % 2 = 1
  p3 : dn n = 1 → 3 ≤ p
  p8 : dn n = 1 → 8 * p ≤ 2 * n

theorem packF {n r p : ℕ} (h : RoomF n r p) :
    ∀ k ∈ oddCols (2 * n), start n r p k + use n r p k ≤ height (2 * n) k ∧
      (k ≠ 1 → 3 ≤ use n r p k) := by
  intro k hk
  have hk' := mem_oddCols.1 hk
  have h3 := height_ge_three_of_mem hk
  by_cases h1 : k = 1
  · subst h1
    have := h.col1
    rw [start_one, use_one]
    exact ⟨by omega, fun h => absurd rfl h⟩
  · by_cases hp : dn n = 1 ∧ k = p
    · obtain ⟨hd, rfl⟩ := hp
      have h4 : 3 < height (2 * n) k :=
        (lt_height (N := 2 * n) (k := k) (by omega) (by omega)).2 (by have := h.p8 hd; norm_num; omega)
      simp only [use, start, h1, hd, and_self, if_true, if_false]
      omega
    · simp only [use, start, h1, hp, if_false]
      omega

theorem uncovered_permF {n r p : ℕ} (hn : 2 ≤ n) (h : RoomF n r p) :
    (uncoveredU (2 * n) (start n r p) (use n r p)).Perm
      (((List.range r).map fun i => 2 ^ i) ++
        (if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ (if dn n = 1 then [p] else [])) := by
  have hh : height (2 * n) 1 = Nat.log 2 (2 * n) + 1 := height_one _
  have hc := h.col1
  have h1mem : (1 : ℕ) ∈ oddCols (2 * n) := mem_oddCols.2 ⟨rfl, by omega⟩
  have key : ∀ k ∈ oddCols (2 * n), uncoveredCol (2 * n) k (start n r p k) (use n r p k) =
      (if k = 1 then ((List.range r).map fun i => 2 ^ i) ++
        (if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) else []) ++
      (if k = p then (if dn n = 1 then [p] else []) else []) := by
    intro k hk
    have hk3 := height_ge_three_of_mem hk
    by_cases h1 : k = 1
    · subst h1
      have hp1 : (if 1 = p then (if dn n = 1 then [p] else []) else []) = [] := by
        by_cases hd : dn n = 1
        · have := h.p3 hd
          rw [if_neg (by omega)]
        · simp [hd]
      rw [hp1, List.append_nil, if_pos rfl, uncoveredCol, start_one, use_one]
      congr 1
      · exact List.map_congr_left fun i _ => by rw [Nat.one_mul]
      · rcases up_cases n with hu | hu
        · rw [hu, show height (2 * n) 1 - r - (height (2 * n) 1 - r - 0) = 0 by omega]
          simp
        · rw [hu] at hc
          rw [hu, show height (2 * n) 1 - r - (height (2 * n) 1 - r - 1) = 1 by omega,
            show r + (height (2 * n) 1 - r - 1) = Nat.log 2 (2 * n) by omega]
          simp
    · rw [if_neg h1, List.nil_append]
      by_cases hp : dn n = 1 ∧ k = p
      · obtain ⟨hd, rfl⟩ := hp
        have e1 : start n r k k = 1 := by simp [start, h1, hd]
        have e2 : use n r k k = height (2 * n) k - 1 := by simp [use, e1, h1]
        rw [uncoveredCol, e1, e2, if_pos rfl, if_pos hd,
          show height (2 * n) k - 1 - (height (2 * n) k - 1) = 0 by omega]
        simp
      · have e1 : start n r p k = 0 := by simp [start, h1, hp]
        have e2 : use n r p k = height (2 * n) k := by simp [use, e1, h1]
        rw [uncoveredCol, e1, e2, show height (2 * n) k - 0 - height (2 * n) k = 0 by omega]
        by_cases hkp : k = p
        · have hd : dn n ≠ 1 := fun hd => hp ⟨hd, hkp⟩
          simp [hkp, hd]
        · simp [hkp]
  unfold uncoveredU
  rw [List.flatMap_congr key]
  refine (flatMap_append_perm _ _ _).symm.trans ?_
  rw [flatMap_ite_mem (nodup_oddCols _) h1mem]
  refine List.Perm.append_left _ ?_
  by_cases hd : dn n = 1
  · have hpmem : p ∈ oddCols (2 * n) := mem_oddCols.2 ⟨h.podd hd, by have := h.p8 hd; omega⟩
    rw [flatMap_ite_mem (nodup_oddCols _) hpmem]
  · simp [hd]

theorem length_uncoveredF {n r p : ℕ} (hn : 2 ≤ n) (h : RoomF n r p) :
    (uncoveredU (2 * n) (start n r p) (use n r p)).length = r + up n + dn n := by
  rw [(uncovered_permF hn h).length_eq]
  rcases up_cases n with hu | hu <;> rcases dn_cases n with hd | hd <;> simp [hu, hd]

/-- `hcount` for any pieces on the cells `1, …, 2^(r−1)` (and the square) -/
theorem board_countF {n r p : ℕ} (hn : 2 ≤ n) (h : RoomF n r p) (P : List Piece) (X : List ℕ)
    (hX : X.length = r)
    (hc : P.flatMap Piece.cells =
      ((List.range r).map fun i => 2 ^ i) ++ (if dn n = 1 then [p ^ 2, p] else []))
    (he : P.flatMap Piece.exps = X ++ (if dn n = 1 then [n, 2 * n] else [])) :
    (frameBases (2 * n)).length + (P.flatMap Piece.cells).length + (P.flatMap Piece.exps).length =
      2 * (uncoveredU (2 * n) (start n r p) (use n r p)).length + (frameExps (2 * n)).length := by
  rw [hc, he, length_uncoveredF hn h]
  obtain ⟨hB, hE⟩ := card_frame n
  rcases dn_cases n with hd | hd <;> simp [hd, hX] <;> omega

/-- `hnum` from a statement about exponents only -/
theorem hnum_of_expsF {n r p : ℕ} (hn : 2 ≤ n) (h : RoomF n r p) (P : List Piece) (X : List ℕ)
    (hc : P.flatMap Piece.cells =
      ((List.range r).map fun i => 2 ^ i) ++ (if dn n = 1 then [p ^ 2, p] else []))
    (he : P.flatMap Piece.exps = X ++ (if dn n = 1 then [n, 2 * n] else [])) (E : List ℕ)
    (hE : (E ++ X ++ (if dn n = 1 then [p ^ 2, n, 2 * n] else [])).Perm
      ((if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n))) :
    (P.flatMap Piece.cells ++ E ++ P.flatMap Piece.exps).Perm
      (uncoveredU (2 * n) (start n r p) (use n r p) ++ frameExps (2 * n)) := by
  have hu := uncovered_permF hn h
  rw [hc, he]
  rw [List.perm_iff_count] at hE hu ⊢
  intro x
  have h1 := hE x; have h2 := hu x
  rcases dn_cases n with hd | hd <;>
    simp only [hd, List.count_append, if_true, if_false, zero_ne_one, List.count_cons,
      List.count_nil] at h1 h2 ⊢ <;> omega

/-- `use_one_quads` with column 1 allowed to be full: `use 1 ≡ 0 (mod 4)` by the count alone -/
theorem use_one_mod4F (n : ℕ) (hn : 2 ≤ n) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
    (pieces : List Piece)
    (hfit : ∀ k ∈ oddCols (2 * n), start k + use k ≤ height (2 * n) k)
    (h3 : ∀ k ∈ cols3 (2 * n), 3 ≤ use k)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount use (cols3 (2 * n)) 3)
    (c5 : T5.length = classCount use (cols3 (2 * n)) 1)
    (c6 : T6.length = classCount use (cols3 (2 * n)) 2)
    (hcount : (frameBases (2 * n)).length + (pieces.flatMap Piece.cells).length +
        (pieces.flatMap Piece.exps).length =
        2 * (uncoveredU (2 * n) start use).length + (frameExps (2 * n)).length)
    (hnum : (pieces.flatMap Piece.cells ++ (T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncoveredU (2 * n) start use ++ frameExps (2 * n))) :
    use 1 % 4 = 0 := by
  have hsumU : (((oddCols (2 * n)).map fun k =>
      (uncoveredCol (2 * n) k (start k) (use k)).length).sum) +
      ((oddCols (2 * n)).map use).sum = ((oddCols (2 * n)).map (height (2 * n))).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [length_uncoveredCol]
    have := hfit k hk
    omega
  have hlenU : (uncoveredU (2 * n) start use).length =
      ((oddCols (2 * n)).map fun k => (uncoveredCol (2 * n) k (start k) (use k)).length).sum := by
    simp [uncoveredU, List.length_flatMap]
  have hB := card_frameBases (2 * n)
  have hS := sum_use use (cols3 (2 * n)) h3
  have hsp : ((oddCols (2 * n)).map use).sum = use 1 + ((cols3 (2 * n)).map use).sum := by
    rw [oddCols_eq _ (by omega), List.map_cons, List.sum_cons]
  have hI := blocksLen_inventory T3 T5 T6 Q l3 l5 l6 l4
  have hl := hnum.length_eq
  simp only [List.length_append, length_flatMap_fst] at hl
  omega

theorem rel_of_flips {F bs' : List Block} (hF : ∀ b ∈ F, ssum b = 0)
    (hf : List.Forall₂ FlipOf F bs') : List.Forall₂ Rel F bs' := by
  induction hf with
  | nil => exact List.Forall₂.nil
  | cons h _ ih =>
      exact List.Forall₂.cons (rel_of_flipOf (hF _ List.mem_cons_self) h)
        (ih (fun b hb => hF b (List.mem_cons_of_mem _ hb)))

/-! ## 4. The frame theorem of coins, crumbs, change with the fine weight -/

/-- **Frame theorem with the fine weight.** Column 1 holds the fine weight (the numbers
`v − 3, v − 1, v, v + 1` on the cells 1, 2, 4, 8), the crumbs `cr` on the cells `16, 32, …`
(one side; offset `torqueFrom 4 cr`), and quads if there is room (`RoomF`: none needed).
The blocks `F` — **all** blocks, coins included, each in one fixed order — are turned by the
scale down to a residual `|R| ≤ 11`, which the fine weight pays. No parity hypothesis, no bank. -/
theorem solution_of_crumbs_fine (n : ℕ) (hn : 2 ≤ n) (p v : ℕ) (hv : 3 ≤ v) (cr : List ℕ)
    (hroom : RoomF n (4 + cr.length) p) (T3 T5 T6 Q : List Block)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount (use3 n p) (cols3 (2 * n)) 3)
    (c5 : T5.length = classCount (use3 n p) (cols3 (2 * n)) 1)
    (c6 : T6.length = classCount (use3 n p) (cols3 (2 * n)) 2)
    (hexps : ((T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++ [v - 3, v - 1, v, v + 1] ++
        cr ++ (if dn n = 1 then [p ^ 2, n, 2 * n] else [])).Perm
      ((if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n)))
    (F : List Block) (hsplit : F.Perm (T3 ++ T5 ++ T6 ++ Q)) (hF : ∀ b ∈ F, ssum b = 0)
    (hg : ∀ i (h : i < F.length), |wsum 0 F[i]| ≤
      11 + ((F.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : (torqueFrom 4 cr : ℤ) ≤ 11 + (F.map fun b => |wsum 0 b|).sum) :
    Nonempty (Solution n) := by
  obtain ⟨bs', hf, hR⟩ := balance_blocks_residual F 11 (torqueFrom 4 cr) hg
    (by rw [abs_of_nonneg (by positivity)]; exact hE)
  obtain ⟨fw, x, hx, hfc, hfe, hfv, hfx⟩ := fine_pays v hv _ hR
  set r := 4 + cr.length with hr
  set P := fw ++ crumbsFrom 4 cr ++ squarePieces n p with hP
  have hsqc : (squarePieces n p).flatMap Piece.cells = if dn n = 1 then [p ^ 2, p] else [] := by
    unfold squarePieces; split_ifs <;> rfl
  have hsqe : (squarePieces n p).flatMap Piece.exps = if dn n = 1 then [n, 2 * n] else [] := by
    unfold squarePieces; split_ifs <;> rfl
  have hsqx : ((squarePieces n p).map Piece.excess).sum = 0 := by
    unfold squarePieces; split_ifs <;> simp
  have hcells : P.flatMap Piece.cells =
      ((List.range r).map fun i => 2 ^ i) ++ (if dn n = 1 then [p ^ 2, p] else []) := by
    rw [hP, List.flatMap_append, List.flatMap_append, hfc, crumbsFrom_cells, hsqc, hr,
      List.range_add, List.map_append, List.map_map]
    rfl
  have hX : (x ++ cr).length = r := by
    rw [List.length_append, hx.length_eq, hr]; simp
  have hexpsP : P.flatMap Piece.exps = (x ++ cr) ++ (if dn n = 1 then [n, 2 * n] else []) := by
    rw [hP, List.flatMap_append, List.flatMap_append, hfe, crumbsFrom_exps, hsqe]
  have hvalid : ∀ q ∈ P, q.Valid := by
    intro q hq
    rw [hP] at hq
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact hfv q hq
      · exact crumbsFrom_valid 4 cr q hq
    · unfold squarePieces at hq
      split_ifs at hq
      · rw [List.mem_singleton.1 hq]; exact Piece.square_valid p n
      · simp at hq
  have hcount := board_countF hn hroom P (x ++ cr) hX hcells hexpsP
  have hnum := hnum_of_expsF hn hroom P (x ++ cr) hcells hexpsP
    ((T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst)) (by
    refine List.Perm.trans ?_ hexps
    rw [List.perm_iff_count]
    intro y
    have := hx.count_eq y
    simp only [List.count_append] at this ⊢
    omega)
  have hpk := packF hroom
  have h3 : ∀ k ∈ cols3 (2 * n), 3 ≤ use n r p k := by
    intro k hk
    have hk' := mem_cols3.1 hk
    exact (hpk k (mem_oddCols.2 ⟨hk'.1, hk'.2.2⟩)).2 (by omega)
  have h1 := use_one_mod4F n hn (start n r p) (use n r p) T3 T5 T6 Q P (fun k hk => (hpk k hk).1)
    h3 l3 l5 l6 l4 (by rw [classCount_use]; exact c3) (by rw [classCount_use]; exact c5)
    (by rw [classCount_use]; exact c6) hcount hnum
  have hN : 4 ≤ 2 * n := by omega
  have hrel : List.Forall₂ Rel F bs' := rel_of_flips hF hf
  refine solution_of_inventory_free n (start n r p) (use n r p) T3 T5 T6 Q P ?_ l3 l5 l6 l4
    (by rw [classCount_oddCols hN _ h1 (by norm_num), classCount_use]; exact c3)
    (by rw [classCount_oddCols hN _ h1 (by norm_num), classCount_use]; exact c5)
    (by rw [classCount_oddCols hN _ h1 (by norm_num), classCount_use]; exact c6)
    hcount hnum hvalid F hsplit bs' hrel ?_
  · intro k hk
    refine ⟨?_, (hpk k hk).1⟩
    by_cases hk1 : k = 1
    · subst hk1; omega
    · exact Or.inr ((hpk k hk).2 hk1)
  · rw [hP, List.map_append, List.map_append, List.sum_append, List.sum_append, hfx,
      crumbsFrom_excess, hsqx]
    ring

end PowerProducts.C6FF

#print axioms PowerProducts.C6FF.solution_of_inventory_free
#print axioms PowerProducts.C6FF.fine_pays
#print axioms PowerProducts.C6FF.balance_blocks_residual
#print axioms PowerProducts.C6FF.solution_of_crumbs_fine
