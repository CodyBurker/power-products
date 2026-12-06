import PowerProducts.Complete

/-!
# Floating ladder (W0/W1 helper H3, `research/m4/w0/absorber/notes.md` §2)

One *stage* of the floating ladder.  Lower pair starts `y` (a predicate `Pr`) are dense below `c`:
every window `(X − δ, X]` with `Xlo ≤ X ≤ c` contains one.  Upper pair starts `U` (strictly
decreasing, in `[c + 2, ucur]`) are used one by one; for the current sum `S` of the coefficient
list `acc` the rule is

  `T = min (S + 2 − δ) Tcap`,  `X = min (u − T) (yprev − 2)`,  `y ∈ (X − δ, X]`,  `Q = u − y`.

Then `T ≤ Q ≤ S + 1`, so `Q :: acc` stays `Complete`, and the ys decrease by ≥ 2 (disjoint pairs,
all `≤ c < u`).  The sum after the stage is at least `flg δ Tcap |U| S` (`flg` = the guaranteed
growth `S ↦ S + min (S + 2 − δ) Tcap`, iterated).  A rung `(y, u)` is the square
`(y, y + 1, u, u + 1)` with `p = 1`, `Q = u − y`.
-/

namespace PowerProducts
namespace FL

/-- Guaranteed sum after `m` rungs starting from sum `S`. -/
def flg (δ Tcap : ℕ) : ℕ → ℕ → ℕ
  | 0, S => S
  | m + 1, S => flg δ Tcap m (S + min (S + 2 - δ) Tcap)

theorem flg_mono (δ Tcap : ℕ) : ∀ m {S S' : ℕ}, S ≤ S' → flg δ Tcap m S ≤ flg δ Tcap m S'
  | 0, _, _, h => h
  | m + 1, S, S', h => by
    simp only [flg]
    apply flg_mono δ Tcap m
    have : min (S + 2 - δ) Tcap ≤ min (S' + 2 - δ) Tcap := min_le_min (by omega) le_rfl
    omega

theorem le_flg (δ Tcap : ℕ) : ∀ m S, S ≤ flg δ Tcap m S
  | 0, _ => le_rfl
  | m + 1, S => by
    simp only [flg]
    exact le_trans (Nat.le_add_right _ _) (le_flg δ Tcap m _)

/-- Rung coefficients: `Q_i = u_i − y_i`, newest first. -/
def rungQ (U ys : List ℕ) : List ℕ := (List.zipWith (fun u y => u - y) U ys).reverse

theorem rungQ_cons (u y : ℕ) (U ys : List ℕ) :
    rungQ (u :: U) (y :: ys) = rungQ U ys ++ [u - y] := by
  simp [rungQ]

/-- **One stage of the floating ladder.** -/
theorem fl_stage (Pr : ℕ → Prop) (δ Xlo c Tcap : ℕ) (hδ : 1 ≤ δ) (hT : 2 ≤ Tcap)
    (hD : ∀ X, Xlo ≤ X → X ≤ c → ∃ y, Pr y ∧ y ≤ X ∧ X < y + δ) :
    ∀ (U acc : List ℕ) (yprev ucur : ℕ),
      U.Pairwise (· > ·) → (∀ u ∈ U, c + 2 ≤ u ∧ u ≤ ucur) →
      Complete acc → δ ≤ acc.sum → ucur + δ ≤ acc.sum + yprev → yprev ≤ c + 2 →
      Xlo + U.length * (δ + 1) + Tcap ≤ c + δ + 3 →
      Xlo + U.length * (δ + 1) + 1 ≤ yprev + δ →
      ∃ ys : List ℕ, ys.length = U.length ∧
        (∀ y ∈ ys, Pr y ∧ Xlo + 1 ≤ y + δ ∧ y ≤ c) ∧
        ys.Pairwise (fun a b => b + 2 ≤ a) ∧ (∀ y ∈ ys, y + 2 ≤ yprev) ∧
        Complete (rungQ U ys ++ acc) ∧
        flg δ Tcap U.length acc.sum ≤ (rungQ U ys ++ acc).sum
  | [], acc, _, _, _, _, hacc, _, _, _, _, _ =>
    ⟨[], rfl, by simp, List.Pairwise.nil, by simp, by simpa [rungQ] using hacc,
      by simp [rungQ, flg]⟩
  | u :: U, acc, yprev, ucur, hU, hUb, hacc, hS, hinv, hyc, hroom, hylo => by
    obtain ⟨hu1, hu2⟩ := hUb u (by simp)
    have hlen : (u :: U).length = U.length + 1 := rfl
    rw [hlen, show (U.length + 1) * (δ + 1) = U.length * (δ + 1) + (δ + 1) by ring] at hroom hylo
    generalize hM : U.length * (δ + 1) = M at hroom hylo
    set S := acc.sum with hSdef
    set T := min (S + 2 - δ) Tcap with hTdef
    set X := min (u - T) (yprev - 2) with hXdef
    have hT1 : T ≤ S + 2 - δ := min_le_left _ _
    have hT2 : T ≤ Tcap := min_le_right _ _
    have hTpos : 1 ≤ T := le_min (by omega) (by omega)
    have hX1 : X ≤ u - T := min_le_left _ _
    have hX2 : X ≤ yprev - 2 := min_le_right _ _
    have hXlo : Xlo + M ≤ X := le_min (by omega) (by omega)
    have hXc : X ≤ c := by omega
    obtain ⟨y, hPy, hyX, hXy⟩ := hD X (by omega) hXc
    -- the coefficient
    have hQ : u - y ≤ S + 1 := by
      rcases le_total (u - T) (yprev - 2) with h | h
      · have : X = u - T := min_eq_left h
        omega
      · have : X = yprev - 2 := min_eq_right h
        omega
    have hQT : T ≤ u - y := by omega
    have hyc' : y ≤ c := by omega
    have hyu : y + 2 ≤ u := by omega
    -- recursive call
    have hU' : U.Pairwise (· > ·) := (List.pairwise_cons.1 hU).2
    have hUb' : ∀ u' ∈ U, c + 2 ≤ u' ∧ u' ≤ u := fun u' hu' =>
      ⟨(hUb u' (by simp [hu'])).1, le_of_lt ((List.pairwise_cons.1 hU).1 u' hu')⟩
    have hacc' : Complete ((u - y) :: acc) := ⟨hQ, hacc⟩
    have hsum' : ((u - y) :: acc).sum = S + (u - y) := by simp [hSdef]; ring
    obtain ⟨ys, hlen', hmem, hpw, hlt, hC, hF⟩ :=
      fl_stage Pr δ Xlo c Tcap hδ hT hD U ((u - y) :: acc) y u hU' hUb' hacc'
        (by rw [hsum']; omega) (by rw [hsum']; omega) (by omega)
        (by rw [hM]; omega) (by rw [hM]; omega)
    refine ⟨y :: ys, by simp [hlen'], ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨hPy, by omega, hyc'⟩
      · exact hmem z hz
    · exact List.pairwise_cons.2 ⟨fun z hz => hlt z hz, hpw⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · omega
      · have := hlt z hz; omega
    · rw [rungQ_cons, List.append_assoc]
      simpa using hC
    · rw [rungQ_cons, List.append_assoc]
      have e : [u - y] ++ acc = (u - y) :: acc := rfl
      rw [e]
      simp only [List.length_cons, flg]
      refine le_trans (flg_mono δ Tcap U.length ?_) hF
      rw [hsum']
      omega

end FL
end PowerProducts
