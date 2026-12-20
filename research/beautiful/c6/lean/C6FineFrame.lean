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

end PowerProducts.C6FF

#print axioms PowerProducts.C6FF.solution_of_inventory_free
#print axioms PowerProducts.C6FF.fine_pays
#print axioms PowerProducts.C6FF.balance_blocks_residual
