import CoinsN.Cover
import CoinsN.Signs

/-!
# Coins, crumbs, change by rule — the balance (agent LF)

`fits`: with room, capacity and cover, the two hypotheses of `solution_of_rule` about the scale
hold — the notes are there (`NotesFit`) and the coins pay the change. No search, no greedy
scale: the sides are fixed, so the remainder is a sum of five small parts.

| part | sides | what is left | bound |
|---|---|---|---|
| fives, torque `A − 2i` (`five_step`) | `+ − − +` | `foursome`: one torque and one step | `6N + 2` |
| sixes, torque `b₀ + 2δ − 16 − 4H` (`six_D`) | `+ −` | `alt_const`: `H mod 2` of them | `3N` |
| domino quads, at most three (`length_dqs_le`) | `+ −` | all | `3(N + 4)` |
| crumbs, at most ten, alternating | | `storque_bounds` | `25N` |
| the switched triple `(w, x, y)` | | torque `x + 2y` | `2N` |

Hence `|R| ≤ Δ + 39N + 14`, below `(T − 1)·Δ` by `45N ≤ T·Δ` (`Capacity.offset`) and `Δ ≤ N`:
`notesFit_of_lt`. The change is at most `Δ/10 + 2` coins (`change_small`), and
`Δ + 20 ≤ 10·#coins` (`Capacity.change`). Cover is used only for "every exponent is `≤ N`".
-/

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame PowerProducts.FC PowerProducts.Coins

variable (P : Params)

/-! ## The torques of the families are linear -/

/-- the fives' torques go down by 2 -/
theorem five_step (i : ℕ) : wsum 0 (P.five (i + 1)) = wsum 0 (P.five i) + (-2) := by
  simp only [Params.five, fiveB_D]; push_cast; ring

/-- the sixes all have the same torque -/
theorem six_D (h : 8 * P.H ≤ P.de) (j : ℕ) (hj : j < P.H) :
    wsum 0 (P.six j) = (P.b0 : ℤ) + 2 * P.de - 16 - 4 * P.H := by
  rw [Params.six, sixB_D]; omega

/-! ## What is left of each family -/

/-- of the fives: one torque and one step -/
theorem fives_abs (N : ℕ) (h : ∀ i < P.F, |wsum 0 (P.five i)| ≤ 6 * (N : ℤ)) :
    |((fivesR P).map (wsum 0)).sum| ≤ 6 * (N : ℤ) + 2 := by
  unfold fivesR
  rw [sum_turn, foursome (-2) (fun i => wsum 0 (P.five i)) (five_step P)]
  have hN : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  split_ifs
  · rw [abs_zero]; omega
  · have := h (P.F - 1) (by omega); rw [abs_le] at this ⊢; constructor <;> omega
  · rw [neg_neg, abs_of_pos (by norm_num)]; omega
  · have := h (P.F - 1) (by omega); rw [abs_le] at this ⊢; constructor <;> omega

/-- of the sixes: at most one -/
theorem sixes_abs (N : ℕ) (h8 : 8 * P.H ≤ P.de)
    (h : 1 ≤ P.H → |wsum 0 (P.six (P.H - 1))| ≤ 3 * (N : ℤ)) :
    |((sixesR P).map (wsum 0)).sum| ≤ 3 * (N : ℤ) := by
  unfold sixesR
  rw [sum_turn, alt_const _ (fun i => wsum 0 (P.six i)) P.H (six_D P h8)]
  rcases Nat.mod_two_eq_zero_or_one P.H with h0 | h1
  · rw [h0, Nat.cast_zero, mul_zero, abs_zero]; positivity
  · rw [h1, Nat.cast_one, mul_one, ← six_D P h8 (P.H - 1) (by omega)]; exact h (by omega)

theorem length_flatMap_le {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length ≤ 1) :
    ∀ l : List α, (l.flatMap f).length ≤ l.length
  | [] => by simp
  | a :: l => by
      have := length_flatMap_le f hf l
      have := hf a
      rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- at most three domino quads: one left-over domino for each free run -/
theorem length_dqs_le (L : P.Lin) (hpos : Position P) (hσ : P.σ % 2 = 1) :
    (dqs P).length ≤ 3 := by
  have hO := length_Os_le P L hpos hσ
  have hV := length_Vs_le P
  have hd := L.dn
  have h1 : (oleft P).length ≤ (Os P).length :=
    length_flatMap_le _ (fun r => by unfold leftover; split_ifs <;> simp) _
  have h2 : (vleft P).length ≤ (Vs P).length :=
    length_flatMap_le _ (fun r => by unfold vleftover; split_ifs <;> simp) _
  simp only [dqs, List.length_append, List.length_map, length_pairs]
  omega

/-- of the domino quads: all three -/
theorem dquads_abs (N : ℕ) (hO : ∀ q ∈ pairs (oleft P), q.1 + 2 ≤ N ∧ q.2 ≤ N)
    (hV : ∀ q ∈ pairs (vleft P), q.1 + 4 ≤ N ∧ q.2 ≤ N) (hlen : (dqs P).length ≤ 3) :
    |((dquadsR P).map (wsum 0)).sum| ≤ 3 * ((N : ℤ) + 4) := by
  have h := abs_alt_le ((N : ℤ) + 4) true (dqs P) (fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      have := hO q hq
      rw [dqB_D, abs_le]; constructor <;> omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      have := hV q hq
      rw [dqB_D, abs_le]; constructor <;> omega)
  have h3 : ((dqs P).length : ℤ) * ((N : ℤ) + 4) ≤ 3 * ((N : ℤ) + 4) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
  exact le_trans h h3

/-! ## The scale -/

/-- **The notes are there and the coins pay the change.** -/
theorem fits (hN : 8 ≤ P.N) (L : P.Lin) (hσ : P.σ % 2 = 1) (hpos : Position P)
    (hcap : Capacity P) (hcov : CoverN P) :
    NotesFit P.Δ (m P) (R1 P) ∧ (pay (afterNotes P.Δ (R1 P))).length ≤ (bank P).length := by
  have hT := hpos.T1
  -- cover: every exponent is `≤ N`
  have hle : ∀ b ∈ P.triples ++ P.T5 ++ P.T6 ++ Qc P, ∀ e ∈ b.map Prod.fst, e ≤ P.N := by
    intro b hb e he
    refine le_of_hexps hcov (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [List.mem_flatMap]
    exact ⟨b, hb, he⟩
  have hcr : ∀ e ∈ cr P, e ≤ P.N := fun e he =>
    le_of_hexps hcov (List.mem_append_left _ (List.mem_append_right _ he))
  -- the last triple
  have h3 : P.x (P.T - 1) + P.y (P.T - 1) ≤ P.N ∧ P.y (P.T - 1) ≤ P.N := by
    have hl := hle (P.tri (P.T - 1)) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))))
    simp only [Params.tri, tripleBlock, List.map, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hl
    exact ⟨hl.2.1, hl.2.2⟩
  have hy : P.y (P.T - 1) = P.a0 + P.Δ + 2 * (P.T - 1) := rfl
  have hΔ : P.Δ = 4 * ((P.T + 1) / 2) := rfl
  have hsw : |if sw P = true then sg (swSide P) * wsum 0 (P.triOdd (P.T - 1)) else 0| ≤
      2 * (P.N : ℤ) := by
    split_ifs
    · rw [← wsum_turn, abs_wsum_turn, Params.triOdd, tripleBlock'_D, abs_le]
      constructor <;> omega
    · rw [abs_zero]; positivity
  -- fives, sixes, domino quads, crumbs
  have h5 := fives_abs P P.N (fun i hi => by
    have hl := hle (P.five i) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
    simp only [Params.five, fiveB, List.map, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hl
    obtain ⟨-, h2, h3, h4, h5⟩ := hl
    exact fiveB_abs _ h3 h5 h2 h4)
  have h6 := sixes_abs P P.N (by have := hpos.I3; have := L.de; omega) (fun hH => by
    have hl := hle (P.six (P.H - 1)) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩)))
    simp only [Params.six, sixB, List.map, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hl
    obtain ⟨h1, -, -, h4, -, h6⟩ := hl
    rw [Params.six, sixB_D, abs_le]; constructor <;> omega)
  have hq : ∀ d l, pairUp d l ⊆ Qc P → ∀ q ∈ pairs l, q.1 + d ≤ P.N ∧ q.2 ≤ P.N := by
    intro d l hsub q hq
    have hl := hle (pairBlock d q.1 q.2) (List.mem_append_right _ (hsub (by
      rw [pairUp_eq_pairs]; exact List.mem_map.2 ⟨q, hq, rfl⟩)))
    simp only [pairBlock, List.map, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hl
    exact ⟨hl.2.1, hl.2.2.1⟩
  have hd := dquads_abs P P.N
    (hq 2 _ fun b hb => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
    (hq 4 _ fun b hb => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))
    (length_dqs_le P L hpos hσ)
  have hst := storque_bounds P.N (cr P) (length_cr_le P L hpos hσ) hcr
  -- the remainder
  have hpar : (0 : ℤ) ≤ (P.Δ : ℤ) * ((m P % 2 : ℕ) : ℤ) ∧
      (P.Δ : ℤ) * ((m P % 2 : ℕ) : ℤ) ≤ P.Δ := by
    rcases Nat.mod_two_eq_zero_or_one (m P) with h | h <;> rw [h] <;> simp
  have hR : |R1 P| ≤ (P.Δ : ℤ) + 39 * (P.N : ℤ) + 14 := by
    unfold R1 C rest
    rw [abs_le] at h5 h6 hd hsw ⊢
    constructor <;> linarith [hst.1, hst.2, hpar.1, hpar.2]
  have hm : (P.T : ℤ) * P.Δ - P.Δ ≤ (m P : ℤ) * P.Δ := by
    unfold m; split_ifs
    · rw [Nat.cast_sub hT, Nat.cast_one, sub_mul, one_mul]
    · linarith [Int.natCast_nonneg P.Δ]
  have hoff : (45 : ℤ) * P.N ≤ (P.T : ℤ) * P.Δ := by exact_mod_cast hcap.offset
  have hΔN : (P.Δ : ℤ) ≤ P.N := by exact_mod_cast (by omega : P.Δ ≤ P.N)
  have hN' : (8 : ℤ) ≤ P.N := by exact_mod_cast hN
  refine ⟨notesFit_of_lt _ _ _ (by linarith), ?_⟩
  have h1 := change_small P.Δ (by omega) (R1 P)
  have h2 := hcap.change
  have h3 := bank_ge P L hpos hσ
  omega

end PowerProducts.CoinsN
