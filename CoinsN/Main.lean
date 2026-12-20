import Coins.Balance
import CoinsN.Layout

/-!
# Coins, crumbs, change by rule — the conditional theorem (agent LF)

`solution_of_rule`: for **every** `n ≥ 2`, the blocks `LR` of `CoinsN/Layout.lean` with the sides
that the rule gives them are a solution as soon as

* `tray`: the crumbs fit in column 1 (and `p` is a column for `d = −1`),
* `CoverN`: every exponent is used exactly once,
* the parity switch has a triple (`sw → 1 ≤ T`),
* the heavier side has the `round(|R1|/2Δ)` notes that change side (`NotesFit`),
* there are as many O-coins as the change uses.

Each hypothesis is decidable; `CoinsN/TestLayout.lean` evaluates them (they hold for
`n = 11, 14, 37, 39` and every `n ∈ [181, 1200]`). Everything else is proved here: the shapes
and the demand, that each block of `LR` is a version of its canonical block (`rel`), that `R1`
is even (`R1_even`), and the balance, which is `Change.notes_and_change` — one equation, no
scale. `CoinsN/Final.lean` discharges the hypotheses for `n ≥ 4096`.
-/

set_option linter.deprecated false

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame PowerProducts.FC PowerProducts.Coins

/-- **Cover**: the exponents of the canonical blocks, the crumbs and (for `d = −1`) the numbers
of the square are exactly the frame's exponents (and `2^t` for `d = +1`). -/
def CoverN (P : Params) : Prop :=
  ((P.triples ++ P.T5 ++ P.T6 ++ Qc P).flatMap (List.map Prod.fst) ++ cr P ++
      (if FC.dn P.n = 1 then [P.p ^ 2, P.σ, 2 * P.σ] else [])).Perm
    ((if FC.up P.n = 1 then [2 ^ Nat.log 2 (2 * P.n)] else []) ++ frameExps (2 * P.n))

/-! ## Versions of blocks -/

theorem forall₂_map {α : Type} {f g : α → Block} : ∀ (l : List α), (∀ a ∈ l, Rel (f a) (g a)) →
    List.Forall₂ Rel (l.map f) (l.map g)
  | [], _ => List.Forall₂.nil
  | a :: l, h => List.Forall₂.cons (h a List.mem_cons_self)
      (forall₂_map l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem rel_self {b : Block} (h : ssum b = 0) : Rel b b := ⟨rfl, List.Perm.refl _, h⟩

theorem dqB_ssum (d x y : ℕ) : ssum (dqB d x y) = 0 := by simp [dqB, ssum, sgn]

theorem dqB_D (d x y : ℕ) : wsum 0 (dqB d x y) = (x : ℤ) + 2 * d - y := by
  simp [dqB, wsum, sgn]; ring

theorem rel_dqB (d x y : ℕ) : Rel (pairBlock d x y) (dqB d x y) := by
  refine ⟨rfl, ?_, dqB_ssum d x y⟩
  rw [List.perm_iff_count]; intro a
  simp only [dqB, pairBlock, List.map_cons, List.map_nil, List.count_cons, List.count_nil]
  omega

variable (P : Params)

theorem rel_triOdd (i : ℕ) : Rel (P.tri i) (P.triOdd i) := by
  refine ⟨rfl, ?_, tripleBlock'_ssum _ _⟩
  rw [List.perm_iff_count]; intro a
  simp only [Params.tri, Params.triOdd, tripleBlock, tripleBlock', List.map_cons, List.map_nil,
    List.count_cons, List.count_nil, Nat.add_comm (P.y i) (P.x i)]
  omega

theorem l3 : ∀ b ∈ P.triples, b.length = 3 := by
  intro b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  rfl

theorem l4 : ∀ b ∈ Qc P, b.length = 4 := by
  intro b hb
  simp only [Qc, List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact (pairUp_zero 2 _ b hb).1
  · exact (pairUp_zero 4 _ b hb).1
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; rfl
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb; rfl

/-- the number of triples is the number of notes, plus the switched one -/
theorem T_eq (hsw : sw P = true → 1 ≤ P.T) : P.T = m P + (if sw P = true then 1 else 0) := by
  unfold m
  by_cases h : sw P = true
  · have := hsw h; rw [if_pos h, if_pos h]; omega
  · rw [if_neg h, if_neg h]; omega

theorem rel_triples (hsw : sw P = true → 1 ≤ P.T) : List.Forall₂ Rel P.triples (triplesR P) := by
  have hT := T_eq P hsw
  unfold Params.triples triplesR notesR
  have hnotes : List.Forall₂ Rel ((List.range (m P)).map P.tri)
      ((List.range (m P)).map fun i =>
        turn (noteSign (notesK P.Δ (R1 P)) (decide (0 < R1 P)) i) (P.tri i)) :=
    forall₂_map _ fun i _ => rel_turn _ (rel_self (tripleBlock_ssum _ _))
  by_cases h : sw P = true
  · rw [if_pos h] at hT ⊢
    rw [hT, List.range_succ, List.map_append]
    refine List.rel_append hnotes ?_
    rw [show m P + 1 - 1 = m P by omega]
    exact List.Forall₂.cons (rel_turn _ (rel_triOdd P _)) List.Forall₂.nil
  · rw [if_neg h] at hT ⊢
    rw [hT, Nat.add_zero, List.append_nil]
    exact hnotes

theorem rel_quads : List.Forall₂ Rel (Qc P) (dquadsR P ++ vcoinsR P ++ coinsR P) := by
  unfold Qc dquadsR dqs vcoinsR coinsR changeR
  refine List.rel_append (List.rel_append (rel_alt true ?_) ?_) (payCoins_rel _ _)
  · rw [pairUp_eq_pairs, pairUp_eq_pairs]
    exact List.rel_append (forall₂_map _ fun q _ => rel_dqB 2 q.1 q.2)
      (forall₂_map _ fun q _ => rel_dqB 4 q.1 q.2)
  · exact forall₂_map _ fun v _ => rel_dqB 4 v (v + 8)

/-- **every block of `LR` is a version of its canonical block** -/
theorem rel (hsw : sw P = true → 1 ≤ P.T) :
    List.Forall₂ Rel (P.triples ++ P.T5 ++ P.T6 ++ Qc P) (LR P) := by
  unfold LR
  refine List.rel_append (List.rel_append (List.rel_append (rel_triples P hsw) ?_) ?_)
    (rel_quads P)
  · exact forall₂_map _ fun i _ => rel_turn _ (rel_self (fiveB_ssum (P.five_sum i)))
  · exact forall₂_map _ fun i _ => rel_turn _ (rel_self (sixB_ssum _ _ _))

/-! ## The balance -/

theorem vcoins_sum : ((vcoinsR P).map (wsum 0)).sum = 0 := by
  unfold vcoinsR
  rw [List.map_map]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hz
  simp only [Function.comp, dqB_D]; push_cast; ring

/-- the switched triple has an odd torque -/
theorem triOdd_odd (hσ : P.σ % 2 = 1) (i : ℕ) : wsum 0 (P.triOdd i) % 2 = 1 := by
  rw [Params.triOdd, tripleBlock'_D, Params.x, Params.y, Params.a0]
  omega

/-- **after the switch the total is even** -/
theorem R1_even (hσ : P.σ % 2 = 1) : R1 P % 2 = 0 := by
  have hΔ : ∀ z : ℤ, (2 : ℤ) ∣ (P.Δ : ℤ) * z := fun z =>
    ⟨2 * ((P.T + 1) / 2 : ℕ) * z, by unfold Params.Δ; push_cast; ring⟩
  have h1 := hΔ ((m P % 2 : ℕ) : ℤ)
  have h2 := hΔ ((P.T % 2 : ℕ) : ℤ)
  have h0 : R0 P = (P.Δ : ℤ) * ((P.T % 2 : ℕ) : ℤ) + rest P := rfl
  have hodd := triOdd_odd P hσ (P.T - 1)
  unfold R1 C
  by_cases h : sw P = true
  · have hs : R0 P % 2 ≠ 0 := by simpa [sw] using h
    rw [if_pos h]
    have hsg : sg (swSide P) * wsum 0 (P.triOdd (P.T - 1)) = wsum 0 (P.triOdd (P.T - 1)) ∨
        sg (swSide P) * wsum 0 (P.triOdd (P.T - 1)) = -wsum 0 (P.triOdd (P.T - 1)) := by
      cases swSide P <;> simp [sg]
    generalize sg (swSide P) * wsum 0 (P.triOdd (P.T - 1)) = S at hsg ⊢
    generalize wsum 0 (P.triOdd (P.T - 1)) = W at hodd hsg
    generalize (P.Δ : ℤ) * ((m P % 2 : ℕ) : ℤ) = A at h1 ⊢
    generalize (P.Δ : ℤ) * ((P.T % 2 : ℕ) : ℤ) = B at h2 h0
    omega
  · have hs : R0 P % 2 = 0 := by simpa [sw] using h
    have hm : m P = P.T := by simp [m, h]
    rw [if_neg h, hm, add_zero, ← h0]; exact hs

/-- **the balance**: the torques of `LR` and the crumbs cancel -/
theorem balance (hσ : P.σ % 2 = 1)
    (hnotes : NotesFit P.Δ (m P) (R1 P))
    (hcoins : (pay (afterNotes P.Δ (R1 P))).length ≤ (bank P).length) :
    ((LR P).map (wsum 0)).sum + storque (cr P) = 0 := by
  have key := notes_and_change P.Δ (m P) P.tri (bank P) (C P) (R1 P) P.tri_D rfl (R1_even P hσ)
    hnotes hcoins
  have hv := vcoins_sum P
  have hC : C P = rest P +
      (if sw P = true then sg (swSide P) * wsum 0 (P.triOdd (P.T - 1)) else 0) := rfl
  have hrest : rest P = ((fivesR P).map (wsum 0)).sum + ((sixesR P).map (wsum 0)).sum +
      ((dquadsR P).map (wsum 0)).sum + storque (cr P) := rfl
  have ht : ((triplesR P).map (wsum 0)).sum = ((notesR P.Δ (m P) (R1 P) P.tri).map (wsum 0)).sum +
      (if sw P = true then sg (swSide P) * wsum 0 (P.triOdd (P.T - 1)) else 0) := by
    unfold triplesR
    rw [List.map_append, List.sum_append]
    by_cases h : sw P = true
    · rw [if_pos h, if_pos h]; simp [wsum_turn]
    · rw [if_neg h, if_neg h]; simp
  have hL : ((LR P).map (wsum 0)).sum = ((triplesR P).map (wsum 0)).sum +
      ((fivesR P).map (wsum 0)).sum + ((sixesR P).map (wsum 0)).sum +
      (((dquadsR P).map (wsum 0)).sum + ((vcoinsR P).map (wsum 0)).sum +
        ((coinsR P).map (wsum 0)).sum) := by
    unfold LR; simp only [List.map_append, List.sum_append]
  have hco : coinsR P = changeR P.Δ (R1 P) (bank P) := rfl
  rw [hL, ht, hco]
  linarith

/-! ## The theorem -/

/-- **Coins, crumbs, change by rule: one `n`.** If the crumbs fit in column 1, every exponent
is used once, the parity switch has a triple, the heavier side has the notes that the rule
moves, and there are as many coins as the change uses, then the blocks `LR` with the crumbs on
column 1 are a solution. -/
theorem solution_of_rule (n : ℕ) (hn : 2 ≤ n)
    (htray : Tray n (cr (params n)).length (params n).p)
    (hcov : CoverN (params n))
    (hsw : sw (params n) = true → 1 ≤ (params n).T)
    (hnotes : NotesFit (params n).Δ (m (params n)) (R1 (params n)))
    (hcoins : (pay (afterNotes (params n).Δ (R1 (params n)))).length ≤ (bank (params n)).length) :
    Nonempty (Solution n) :=
  solution_of_orders n hn (params n).p (params n).σ (cr (params n)) htray
    (params n).triples (params n).T5 (params n).T6 (Qc (params n))
    (l3 _) (params n).l5 (params n).l6 (l4 _)
    (by simp [Params.triples]; rfl) (params n).length_T5 (params n).length_T6 hcov
    (LR (params n)) (rel _ hsw) (balance _ (sigma_spec (2 * n)).1 hnotes hcoins)

end PowerProducts.CoinsN
