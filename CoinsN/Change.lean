import LN.Assemble
import LN.Closure

/-!
# Notes and change (Agent K's rule; Lean: agent LF)

The balance of "coins, crumbs, change" by rule (`research/beautiful/k6/CANDIDATE_COINS.md` §2,
item 7, and `k6/scripts/coins_fc.py`), in a form that does not depend on the layout:

* `turn s b`: the block `b` on its side (`s = true`) or mirrored; `alt`: sides alternating;
* **notes**: `m` blocks of one torque `Δ` with the sides `+ − + − …` (`noteSign`); if the total
  is `R`, then `notesK Δ R = round(|R| / 2Δ)` notes of the heavier side change side and leave
  `afterNotes Δ R`, with `|afterNotes Δ R| ≤ Δ` (`afterNotes_le`); `notes_sum`: the sum of the
  signs, for every number of notes;
* **change**: an even amount `a` is paid by coins in the orders `10, …, 10` and `8 − 6`,
  `10 − 6`, `6`, `8` (`change`, `change_sum`; at most `a/10 + 2` coins, `change_length`);
  `coinB x z` is the coin `{x, x+2, x+4, x+6}` in the order of torque `z`; `payCoins xs zs`
  puts the first coins in the orders `zs` and the others in the order of torque 0;
* **`notes_and_change`**: `m` notes of torque `Δ`, coins `xs`, everything else of torque `C`,
  the total `R = Δ·(m mod 2) + C` even. If the heavier side has `notesK Δ R` notes and there are
  as many coins as the change needs, the explicit orientations have total torque 0.
  Nothing else is asked: no minimum number of coins or notes.
-/

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame

/-! ## Sides -/

/-- a side as a sign -/
def sg (s : Bool) : ℤ := if s then 1 else -1

/-- the block on its side, or mirrored -/
def turn (s : Bool) (b : Block) : Block := if s then b else flipB b

theorem wsum_turn (s : Bool) (b : Block) : wsum 0 (turn s b) = sg s * wsum 0 b := by
  cases s <;> simp [turn, sg, wsum_flipB]

theorem rel_turn {b b' : Block} (s : Bool) (h : Rel b b') : Rel b (turn s b') := by
  cases s
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · simp only [turn, Bool.false_eq_true, ite_false]; rw [length_flipB, h1]
    · simp only [turn, Bool.false_eq_true, ite_false]; rw [exps_flipB]; exact h2
    · simp only [turn, Bool.false_eq_true, ite_false]; rw [ssum_flipB, h3]; simp
  · exact h

/-- sides alternating along a list -/
def alt : Bool → List Block → List Block
  | _, [] => []
  | s, b :: l => turn s b :: alt (!s) l

theorem rel_alt : ∀ {A B : List Block} (s : Bool), List.Forall₂ Rel A B →
    List.Forall₂ Rel A (alt s B)
  | _, _, _, List.Forall₂.nil => List.Forall₂.nil
  | _, _, s, List.Forall₂.cons h hf => List.Forall₂.cons (rel_turn s h) (rel_alt (!s) hf)

theorem abs_wsum_turn (s : Bool) (b : Block) : |wsum 0 (turn s b)| = |wsum 0 b| := by
  rw [wsum_turn]; cases s <;> simp [sg]

/-- alternating sides: the total is at most the sum of the absolute values -/
theorem abs_alt_le (M : ℤ) : ∀ (s : Bool) (l : List Block), (∀ b ∈ l, |wsum 0 b| ≤ M) →
    |((alt s l).map (wsum 0)).sum| ≤ l.length * M
  | _, [], _ => by simp [alt]
  | s, b :: l, h => by
      have ih := abs_alt_le M (!s) l (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hb := h b List.mem_cons_self
      rw [← abs_wsum_turn s b] at hb
      simp only [alt, List.map_cons, List.sum_cons, List.length_cons]
      have := abs_add_le (wsum 0 (turn s b)) ((alt (!s) l).map (wsum 0)).sum
      push_cast; linarith

/-! ## Notes -/

/-- the side of note `i`: `+ − + − …`, except that the first `k` notes of the side `want` have
changed side -/
def noteSign (k : ℕ) (want : Bool) (i : ℕ) : Bool :=
  if decide (i % 2 = 0) = want ∧ i / 2 < k then !want else decide (i % 2 = 0)

/-- the sum of the signs of `m` notes of which (up to) `k` of the side `want` changed side -/
theorem notes_sum (k : ℕ) (want : Bool) : ∀ m : ℕ,
    ((List.range m).map fun i => sg (noteSign k want i)).sum =
      ((m % 2 : ℕ) : ℤ) - 2 * sg want * ((min k ((m + if want then 1 else 0) / 2) : ℕ) : ℤ)
  | 0 => by cases want <;> simp
  | m + 1 => by
      have ih := notes_sum k want m
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
      cases want <;> rcases hm with hm | hm <;> by_cases hk : m / 2 < k <;>
        simp [noteSign, sg, hm, hk] <;> omega

/-- the number of notes that change side: `round(|R| / 2Δ)` -/
def notesK (Δ : ℕ) (R : ℤ) : ℕ := (R.natAbs + Δ) / (2 * Δ)

/-- what is left after the notes -/
def afterNotes (Δ : ℕ) (R : ℤ) : ℤ := R - sg (decide (0 < R)) * (2 * Δ * notesK Δ R)

/-- after the notes at most `Δ` is left -/
theorem afterNotes_le (Δ : ℕ) (hΔ : 0 < Δ) (R : ℤ) : |afterNotes Δ R| ≤ Δ := by
  unfold afterNotes notesK
  have h1 := Nat.div_mul_le_self (R.natAbs + Δ) (2 * Δ)
  have h2 := Nat.lt_div_mul_add (a := R.natAbs + Δ) (b := 2 * Δ) (Nat.mul_pos (by norm_num) hΔ)
  set q := (R.natAbs + Δ) / (2 * Δ)
  have e : (2 : ℤ) * Δ * q = ((q * (2 * Δ) : ℕ) : ℤ) := by push_cast; ring
  rw [e]
  generalize q * (2 * Δ) = w at h1 h2 ⊢
  rw [abs_le]
  by_cases hR : 0 < R
  · simp only [hR, decide_true, sg, ite_true]; constructor <;> omega
  · simp only [hR, decide_false, sg, Bool.false_eq_true, ite_false]; constructor <;> omega

theorem afterNotes_even (Δ : ℕ) (R : ℤ) (hR : R % 2 = 0) :
    afterNotes Δ R % 2 = 0 := by
  unfold afterNotes
  obtain ⟨c, hc⟩ : ∃ c : ℤ, sg (decide (0 < R)) * (2 * Δ * notesK Δ R) = 2 * c :=
    ⟨sg (decide (0 < R)) * (Δ * notesK Δ R), by ring⟩
  rw [hc]; omega

/-! ## Change -/

/-- the coin `{x, x+2, x+4, x+6}` in the orders of torque 0, 6, 8, 10 -/
def q0 (x : ℕ) : Block := [(x + 2, false), (x, true), (x + 6, true), (x + 4, false)]
def q6 (x : ℕ) : Block := [(x + 4, false), (x, true), (x + 6, true), (x + 2, false)]
def q8 (x : ℕ) : Block := [(x, true), (x + 2, false), (x + 4, false), (x + 6, true)]
def q10 (x : ℕ) : Block := [(x, true), (x + 4, false), (x + 2, false), (x + 6, true)]

/-- the coin `{x, x+2, x+4, x+6}` in the order of torque `z ∈ {0, ±6, ±8, ±10}` -/
def coinB (x : ℕ) (z : ℤ) : Block :=
  if z = 6 then q6 x else if z = -6 then flipB (q6 x) else if z = 8 then q8 x
  else if z = -8 then flipB (q8 x) else if z = 10 then q10 x else if z = -10 then flipB (q10 x)
  else q0 x

theorem coinB_mem (x : ℕ) (z : ℤ) : coinB x z ∈ apOrders x := by
  unfold coinB
  split_ifs <;> simp [apOrders, q0, q6, q8, q10]

theorem coinB_rel (x : ℕ) (z : ℤ) : Rel (apBlock x) (coinB x z) :=
  rel_of_apOrders (apBlock_isAPQuad x).1 (apBlock_isAPQuad x).2 (coinB_mem x z)

theorem coinB_D (x : ℕ) {z : ℤ} (hz : coin z) : wsum 0 (coinB x z) = z := by
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [coinB, q0, q6, q8, q10, flipB, wsum, sgn] <;> ring

/-- the orders of the coins that pay the even amount `a`: tens, and `8 − 6`, `10 − 6`, `6`, `8`
for the rest -/
def change (a : ℕ) : List ℤ :=
  List.replicate (a / 10) 10 ++
    (if a % 10 = 2 then [8, -6] else if a % 10 = 4 then [10, -6] else if a % 10 = 6 then [6]
      else if a % 10 = 8 then [8] else [])

theorem change_sum (a : ℕ) (h : a % 2 = 0) : (change a).sum = a := by
  unfold change
  rw [List.sum_append, List.sum_replicate, nsmul_eq_mul]
  split_ifs <;> simp <;> omega

theorem change_coin (a : ℕ) : ∀ z ∈ change a, coin z := by
  intro z hz
  unfold change at hz
  rcases List.mem_append.1 hz with hz | hz
  · rw [List.eq_of_mem_replicate hz]; simp [coin]
  · split_ifs at hz <;> simp at hz <;> rcases hz with rfl | rfl <;> simp [coin]

theorem change_length (a : ℕ) : (change a).length ≤ a / 10 + 2 := by
  unfold change
  rw [List.length_append, List.length_replicate]
  split_ifs <;> simp

theorem coin_neg {z : ℤ} (h : coin z) : coin (-z) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coin]

/-- the torques of the coins that pay `r` (their sum is `−r` when `r` is even) -/
def pay (r : ℤ) : List ℤ := (change r.natAbs).map fun z => z * (if 0 < r then -1 else 1)

theorem pay_sum (r : ℤ) (h : r % 2 = 0) : (pay r).sum = -r := by
  unfold pay
  rw [List.sum_map_mul_right, List.map_id', change_sum _ (by omega)]
  split_ifs <;> omega

theorem pay_coin (r : ℤ) : ∀ z ∈ pay r, coin z := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
  have := change_coin _ w hw
  split_ifs
  · rw [mul_neg_one]; exact coin_neg this
  · rw [mul_one]; exact this

theorem pay_length (r : ℤ) : (pay r).length ≤ r.natAbs / 10 + 2 := by
  unfold pay; rw [List.length_map]; exact change_length _

/-- the first coins in the orders `zs`, the others in the order of torque 0 -/
def payCoins : List ℕ → List ℤ → List Block
  | [], _ => []
  | x :: xs, [] => coinB x 0 :: payCoins xs []
  | x :: xs, z :: zs => coinB x z :: payCoins xs zs

theorem payCoins_rel : ∀ (xs : List ℕ) (zs : List ℤ),
    List.Forall₂ Rel (xs.map apBlock) (payCoins xs zs)
  | [], _ => by simp [payCoins]
  | x :: xs, [] => by
      simp only [payCoins, List.map_cons]
      exact List.Forall₂.cons (coinB_rel x 0) (payCoins_rel xs [])
  | x :: xs, z :: zs => by
      simp only [payCoins, List.map_cons]
      exact List.Forall₂.cons (coinB_rel x z) (payCoins_rel xs zs)

theorem payCoins_sum : ∀ (xs : List ℕ) (zs : List ℤ), zs.length ≤ xs.length →
    (∀ z ∈ zs, coin z) → ((payCoins xs zs).map (wsum 0)).sum = zs.sum
  | [], [], _, _ => by simp [payCoins]
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, [], _, _ => by
      have ih := payCoins_sum xs [] (by simp) (by simp)
      simp only [payCoins, List.map_cons, List.sum_cons, ih, List.sum_nil, add_zero]
      exact coinB_D x (by simp [coin])
  | x :: xs, z :: zs, h, hc => by
      have ih := payCoins_sum xs zs (by simpa using h) (fun w hw => hc w (List.mem_cons_of_mem _ hw))
      simp only [payCoins, List.map_cons, List.sum_cons, ih]
      rw [coinB_D x (hc z List.mem_cons_self)]

/-! ## Notes and change -/

/-- the `m` notes after the rule: the heavier side gives `notesK Δ R` of them -/
def notesR (Δ m : ℕ) (R : ℤ) (note : ℕ → Block) : List Block :=
  (List.range m).map fun i => turn (noteSign (notesK Δ R) (decide (0 < R)) i) (note i)

/-- the coins after the rule: the first ones pay what the notes leave -/
def changeR (Δ : ℕ) (R : ℤ) (xs : List ℕ) : List Block := payCoins xs (pay (afterNotes Δ R))

/-- enough notes on the heavier side: the `k`-th note of that side is among the `m` notes -/
def NotesFit (Δ m : ℕ) (R : ℤ) : Prop :=
  notesK Δ R = 0 ∨ 2 * (notesK Δ R - 1) + (if 0 < R then 0 else 1) < m

instance (Δ m : ℕ) (R : ℤ) : Decidable (NotesFit Δ m R) := by unfold NotesFit; infer_instance

/-- **Notes and change.** `m` notes of one torque `Δ` with the sides `+ − + − …`, coins
`xs`, everything else of total torque `C`; the total `R = Δ·(m mod 2) + C` is even. If the
heavier side has `round(|R|/2Δ)` notes and there are as many coins as the change uses, then
the notes `notesR` and the coins `changeR` balance `C` exactly. -/
theorem notes_and_change (Δ m : ℕ) (note : ℕ → Block) (xs : List ℕ) (C R : ℤ)
    (hnote : ∀ i, wsum 0 (note i) = Δ)
    (hR : R = (Δ : ℤ) * ((m % 2 : ℕ) : ℤ) + C) (heven : R % 2 = 0)
    (hk : NotesFit Δ m R) (hc : (pay (afterNotes Δ R)).length ≤ xs.length) :
    ((notesR Δ m R note).map (wsum 0)).sum + ((changeR Δ R xs).map (wsum 0)).sum + C = 0 := by
  have h1 : ((notesR Δ m R note).map (wsum 0)).sum =
      (Δ : ℤ) * (((m % 2 : ℕ) : ℤ) - 2 * sg (decide (0 < R)) * (notesK Δ R : ℤ)) := by
    have e : (notesR Δ m R note).map (wsum 0) =
        (List.range m).map fun i => sg (noteSign (notesK Δ R) (decide (0 < R)) i) * (Δ : ℤ) := by
      simp only [notesR, List.map_map]
      exact List.map_congr_left fun i _ => by simp only [Function.comp, wsum_turn, hnote]
    rw [e, List.sum_map_mul_right, notes_sum]
    have hmin : min (notesK Δ R) ((m + if decide (0 < R) = true then 1 else 0) / 2) = notesK Δ R := by
      unfold NotesFit at hk
      by_cases h0 : 0 < R <;> simp only [h0, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true] at hk ⊢ <;> omega
    rw [hmin]; ring
  have h2 : ((changeR Δ R xs).map (wsum 0)).sum = -afterNotes Δ R := by
    unfold changeR
    rw [payCoins_sum xs _ hc (pay_coin _), pay_sum _ (afterNotes_even Δ R heven)]
  rw [h1, h2]
  unfold afterNotes
  linear_combination (-1 : ℤ) * hR

/-- the change uses at most `Δ/10 + 2` coins -/
theorem change_small (Δ : ℕ) (hΔ : 0 < Δ) (R : ℤ) :
    (pay (afterNotes Δ R)).length ≤ Δ / 10 + 2 := by
  have h := afterNotes_le Δ hΔ R
  have h2 := pay_length (afterNotes Δ R)
  have h3 : (afterNotes Δ R).natAbs ≤ Δ := by
    rw [abs_le] at h; omega
  have : (afterNotes Δ R).natAbs / 10 ≤ Δ / 10 := Nat.div_le_div_right h3
  omega

end PowerProducts.CoinsN
