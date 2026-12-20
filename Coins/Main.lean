import Coins.Spec

/-!
# Coins — the conditional theorem (agent LF)

`solution_of_specs`: for `n ≥ n₀`, room, capacity, cover and balance give a solution, by
`FC.solution_of_crumbs_unsorted`. Proved here from the definitions alone: the shapes of the
blocks, the demand (`T, F, H` are the class counts by definition), `hsplit`, `hQ`, `hK`, at most
ten crumbs (`length_cr_le`: three or four O-runs, two V-runs, four members of odd dominoes, `2^t`),
`FC.Room`. `coins_of_obligations`: the five obligations of `Coins/Spec.lean` give a solution for
every `n ≥ n₀`.
-/

namespace PowerProducts.Coins

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

namespace Params

variable (P : Params)

/-! ## Shapes -/

theorem l3 : ∀ b ∈ P.T3, b.length = 3 := by
  intro b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  unfold triS; split_ifs <;> rfl

theorem l5 : ∀ b ∈ P.T5, b.length = 5 := by
  intro b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  rfl

theorem l6 : ∀ b ∈ P.T6, b.length = 6 := by
  intro b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  rfl

theorem dquads_spec : ∀ b ∈ P.dquads, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact pairUp_zero 4 _ b hb
  · exact pairUp_zero 2 _ b hb

theorem l4 : ∀ b ∈ P.Q, b.length = 4 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact (P.dquads_spec b hb).1
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
    rfl

theorem length_T3 : P.T3.length = P.T := by simp [T3]
theorem length_T5 : P.T5.length = P.F := by simp [T5]
theorem length_T6 : P.T6.length = P.H := by simp [T6]

/-! ## The scale's lists -/

theorem hsplit : (P.Fl ++ P.Qa).Perm (P.T3 ++ P.T5 ++ P.T6 ++ P.Q) := by
  simp [Fl, core, Q, List.append_assoc]

theorem hQ : List.Forall₂ IsAPQuad P.bank P.Qa := (apBlocks_spec P.bank).1

/-! ## At most ten crumbs -/

theorem length_cr : P.cr.length = P.crRaw.length := by simp [cr]

theorem length_cr_le : P.cr.length ≤ 10 := by
  have h := length_crumbsOf_le P.Os P.Vs 0
  have hud := FC.up_dn P.n
  have hO : P.Os.length = 3 + (if P.dn = 1 then 1 else 0) := by
    unfold Os; split_ifs <;> rfl
  have hV : P.Vs.length = 2 := rfl
  have hu : P.up = FC.up P.n := rfl
  have hd : P.dn = FC.dn P.n := rfl
  rw [length_cr, crRaw, List.length_append]
  split_ifs at hO ⊢ <;> simp <;> omega

end Params

/-! ## The theorem -/

/-- **One `n ≥ n₀`.** Room, capacity, cover and balance give a solution. -/
theorem solution_of_specs (n : ℕ) (hn : n₀ ≤ n) (hPos : Position (params n))
    (hCap : Capacity (params n)) (hCov : CoverSpec (params n)) (hBal : BalanceSpec (params n)) :
    Nonempty (Solution n) := by
  have hn' : 4096 ≤ n := hn
  have hroom : Room n (params n).cr.length (params n).p :=
    room_of_le hn' (params n).length_cr_le (fun h => by
      obtain ⟨h1, h2, h3, -⟩ := hPos.sq h
      exact ⟨h1, h2, h3⟩)
  have hK : 2 ≤ (params n).bank.length := by have := hCap.change; omega
  exact solution_of_crumbs_unsorted n (by omega) (params n).p (params n).σ (params n).cr hroom
    (params n).T3 (params n).T5 (params n).T6 (params n).Q
    (params n).l3 (params n).l5 (params n).l6 (params n).l4
    (params n).length_T3 (params n).length_T5 (params n).length_T6 hCov
    (params n).Fl (params n).Qa (params n).bank (params n).hsplit hBal.hF (params n).hQ hK
    (params n).M hBal.hM hBal.hsmall hBal.hE hBal.hpar

/-- **The theorem from the obligations**: a solution for every `n ≥ n₀ = 4096`. -/
theorem coins_of_obligations (hCount : CountObl) (hPos : PositionObl) (hCap : CapacityObl)
    (hCov : CoverObl) (hBal : BalanceObl) : ∀ n, n₀ ≤ n → Nonempty (Solution n) := by
  intro n hn
  have hC := hCount n
  have hP := hPos n hn hC
  have hK := hCap n hn hC hP
  have hV := hCov n hn hP
  exact solution_of_specs n hn hP hK hV (hBal n hn hP hK hV)

end PowerProducts.Coins
