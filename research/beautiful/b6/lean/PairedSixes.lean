import LN.Families

/-!
# Paired sixes, conserved torque of the triples, and the slider (Agent B6)

Same conventions as `PairedFives.lean` (`LN/Families.lean`, `LN/TileFrame.lean`,
`LN/Balance.lean`): a block is a list of `(exponent, side)` from the bottom cell upwards,
`true` = left = `+`; `ssum` signed sum; `wsum 0` the torque `D`; `flipB` turns a tile over.

## Paired sixes

Twelve consecutive numbers of one parity `x, x+2, …, x+22` (three coins) are two sixes

    A = [ x,     −(x+2),  x+4,    −(x+6),  −(x+8),  x+12   ]
    B = [ x+10,  −(x+16), −(x+20), x+18,    x+22,   −(x+14) ]

with `ssum = 0` and the same torque `D(A) = D(B) = 16 − x` (`sixA_D`, `sixB_D`); turning `B`
over balances the pair wherever the two tiles start (`six_balance_at`); the twelve exponents are
`run x 2 12` permuted (`six_exps`), hence distinct (`six_nodup`).

## Conserved torque

* slide triples `tripleBlock (s0 + 2j) (b0 + 2j)` (the C-run): `D = b0 − s0` for every `j`
  (`slide_D_const`);
* fold triples `(s, v) ↦ (s + 2, v − 4)` (the A-run) in the order `tripleBlock'`:
  `D = v + 2s` is the same for both (`fold_D_const`), and for the whole A-run
  (`aPairs_D_const`): every `tripleBlock'` of `aPairs s0 vb k` has `D = vb + 4(k−1) + 2 s0`.
  So two triples of the same run, one of them turned over, balance (`fold_pair_balance`,
  `slide_pair_balance`).

## The slider

* the three rotations of a triple have torques `v − s`, `v + 2s`, `−(2v + s)`, sum zero
  (`rot_sum`);
* two fold triples `i` steps apart in the order `tripleBlock`, one turned over: `6 i`
  (`fold_slider`);
* three fold triples of one run, one in each rotation, same side: `6 t` (`fold_trio`);
* the fold torques continue the slide torque: `ruler_gap` (arithmetic of the layout's budget).
-/

namespace PowerProducts.B6

open PowerProducts PowerProducts.TileFrame

/-! ## Paired sixes -/

def sixA (x : ℕ) : Block :=
  [(x, true), (x + 2, false), (x + 4, true), (x + 6, false), (x + 8, false), (x + 12, true)]

def sixB (x : ℕ) : Block :=
  [(x + 10, true), (x + 16, false), (x + 20, false), (x + 18, true), (x + 22, true),
    (x + 14, false)]

theorem sixA_length (x : ℕ) : (sixA x).length = 6 := rfl
theorem sixB_length (x : ℕ) : (sixB x).length = 6 := rfl

theorem sixA_ssum (x : ℕ) : ssum (sixA x) = 0 := by simp [sixA, ssum, sgn]; ring
theorem sixB_ssum (x : ℕ) : ssum (sixB x) = 0 := by simp [sixB, ssum, sgn]; ring

/-- `D(A) = 16 − x` -/
theorem sixA_D (x : ℕ) : wsum 0 (sixA x) = 16 - (x : ℤ) := by simp [sixA, wsum, sgn]; ring

/-- `D(B) = 16 − x` -/
theorem sixB_D (x : ℕ) : wsum 0 (sixB x) = 16 - (x : ℤ) := by simp [sixB, wsum, sgn]; ring

theorem six_same_D (x : ℕ) : wsum 0 (sixA x) = wsum 0 (sixB x) := by rw [sixA_D, sixB_D]

theorem sixB_flip_ssum (x : ℕ) : ssum (flipB (sixB x)) = 0 := by
  rw [ssum_flipB, sixB_ssum, neg_zero]

/-- **the pair of sixes balances** -/
theorem six_balance (x : ℕ) : wsum 0 (sixA x) + wsum 0 (flipB (sixB x)) = 0 := by
  rw [wsum_flipB, sixA_D, sixB_D]; ring

/-- … wherever the two tiles start -/
theorem six_balance_at (i j x : ℕ) : wsum i (sixA x) + wsum j (flipB (sixB x)) = 0 := by
  have hb := six_balance x
  rw [wsum_shift i, wsum_shift j, sixA_ssum, sixB_flip_ssum]
  linarith

/-- the twelve exponents are twelve consecutive numbers of one parity -/
theorem six_exps (x : ℕ) : (bexps [sixA x, sixB x]).Perm (run x 2 12) := by
  have e : run x 2 12 = [x, x + 2, x + 4, x + 6, x + 8, x + 10, x + 12, x + 14, x + 16, x + 18,
      x + 20, x + 22] := by
    simp [run, List.range_succ]
  simp only [bexps, sixA, sixB, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, e]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_cons, List.count_nil]
  ring

theorem six_nodup (x : ℕ) : (bexps [sixA x, sixB x]).Nodup :=
  (six_exps x).nodup_iff.2 (nodup_run (by norm_num) 12)

/-! ## Conserved torque -/

/-- every slide triple of a C-run has the same torque `b0 − s0` -/
theorem slide_D_const (s0 b0 j : ℕ) :
    wsum 0 (tripleBlock (s0 + 2 * j) (b0 + 2 * j)) = (b0 : ℤ) - s0 := by
  rw [tripleBlock_D]; push_cast; ring

/-- two slide triples of one run, one turned over, balance wherever they start -/
theorem slide_pair_balance (i j s0 b0 k l : ℕ) :
    wsum i (tripleBlock (s0 + 2 * k) (b0 + 2 * k)) +
      wsum j (flipB (tripleBlock (s0 + 2 * l) (b0 + 2 * l))) = 0 := by
  rw [wsum_shift i, wsum_shift j, ssum_flipB, wsum_flipB, tripleBlock_ssum, tripleBlock_ssum,
    slide_D_const, slide_D_const]
  ring

/-- neighbouring fold triples `(s, v + 4)`, `(s + 2, v)` in the order `(−b, v, s)` have the same
torque -/
theorem fold_D_const (s v : ℕ) :
    wsum 0 (tripleBlock' s (v + 4)) = wsum 0 (tripleBlock' (s + 2) v) := by
  rw [tripleBlock'_D, tripleBlock'_D]; push_cast; ring

/-- every fold triple of an A-run, in the order `(−b, v, s)`, has torque `vb + 4(k−1) + 2 s0` -/
theorem aPairs_D_const : ∀ (s0 vb k : ℕ) (p : ℕ × ℕ), p ∈ aPairs s0 vb k →
    wsum 0 (tripleBlock' p.1 p.2) + 4 = (vb : ℤ) + 4 * k + 2 * s0
  | _, _, 0, p, hp => by simp [aPairs] at hp
  | s0, vb, k + 1, p, hp => by
    rw [aPairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [tripleBlock'_D]; push_cast; ring
    · have ih := aPairs_D_const (s0 + 2) vb k p hp
      rw [ih]; push_cast; ring

/-- two fold triples of one A-run in the order `(−b, v, s)`, one turned over, balance wherever
they start -/
theorem fold_pair_balance (i j s0 vb k : ℕ) (p q : ℕ × ℕ) (hp : p ∈ aPairs s0 vb k)
    (hq : q ∈ aPairs s0 vb k) :
    wsum i (tripleBlock' p.1 p.2) + wsum j (flipB (tripleBlock' q.1 q.2)) = 0 := by
  have h1 := aPairs_D_const s0 vb k p hp
  have h2 := aPairs_D_const s0 vb k q hq
  rw [wsum_shift i, wsum_shift j, ssum_flipB, wsum_flipB, tripleBlock'_ssum, tripleBlock'_ssum]
  linarith

/-! ## The slider -/

/-- the third rotation of a triple: `(v, s, −b)` -/
def tripleBlock'' (s v : ℕ) : Block := [(v, true), (s, true), (s + v, false)]

theorem tripleBlock''_ssum (s v : ℕ) : ssum (tripleBlock'' s v) = 0 := by
  simp [tripleBlock'', ssum, sgn]

theorem tripleBlock''_D (s v : ℕ) : wsum 0 (tripleBlock'' s v) = -(2 * (v : ℤ) + s) := by
  simp [tripleBlock'', wsum, sgn]; ring

/-- the three rotations of one triple have total torque zero -/
theorem rot_sum (s v : ℕ) :
    wsum 0 (tripleBlock s v) + wsum 0 (tripleBlock' s v) + wsum 0 (tripleBlock'' s v) = 0 := by
  rw [tripleBlock_D, tripleBlock'_D, tripleBlock''_D]; ring

/-- **the slider**: two fold triples `i` steps apart, both in the order `(s, −b, v)`, one turned
over: total torque `6 i`, wherever they start -/
theorem fold_slider (a b s v i : ℕ) :
    wsum a (tripleBlock s (v + 4 * i)) + wsum b (flipB (tripleBlock (s + 2 * i) v)) = 6 * (i : ℤ) := by
  rw [wsum_shift a, wsum_shift b, ssum_flipB, wsum_flipB, tripleBlock_ssum, tripleBlock_ssum,
    tripleBlock_D, tripleBlock_D]
  push_cast; ring

/-- **the trio**: three fold triples of one run (so `v' + 2 s'` is the run's constant), one in each
rotation, on the same side: total torque `6 t`, where `t` is the distance of the first and the
third.  An odd number of fold triples is therefore pairs + one trio. -/
theorem fold_trio (s v t s' v' : ℕ) (h : v' + 2 * s' = v + 4 * t + 2 * s) :
    wsum 0 (tripleBlock s (v + 4 * t)) + wsum 0 (tripleBlock' s' v') +
      wsum 0 (tripleBlock'' (s + 2 * t) v) = 6 * (t : ℤ) := by
  have h' : (v' : ℤ) + 2 * s' = v + 4 * t + 2 * s := by exact_mod_cast h
  rw [tripleBlock_D, tripleBlock'_D, tripleBlock''_D]
  push_cast; linarith

/-- **one ruler**: the least fold torque `v − s = 2σ − (σ + 2(a − 1))` (last fold triple, order
`(s, −b, v)`) exceeds the slide torque `Δ = 4(c + h + ι)` by `2σ − τ + 2ε − 2h`, a small odd
number, because `S = {σ, σ+2, …, τ}` is used up as `a + ε + c + (c + h + 2ι)`.  So the torques of
the triples are `Δ` (slide) and `Δ + d₀ + 6k` (fold): one ruler. -/
theorem ruler_gap (σ τ S a c h ε ι : ℤ) (hS : 2 * S = τ - σ + 2)
    (hb : a + ε + c + (c + h + 2 * ι) = S) :
    (2 * σ - (σ + 2 * (a - 1))) - 4 * (c + h + ι) = 2 * σ - τ + 2 * ε - 2 * h := by
  linarith

/-! ## The example of n = 87: `x = 105`, both sixes have `D = −89` -/

example : sixA 105 = [(105, true), (107, false), (109, true), (111, false), (113, false),
    (117, true)] := by decide
example : sixB 105 = [(115, true), (121, false), (125, false), (123, true), (127, true),
    (119, false)] := by decide
example : wsum 0 (sixA 105) = -89 := by decide
example : wsum 0 (sixB 105) = -89 := by decide

end PowerProducts.B6

#print axioms PowerProducts.B6.sixA_ssum
#print axioms PowerProducts.B6.sixB_ssum
#print axioms PowerProducts.B6.sixA_D
#print axioms PowerProducts.B6.sixB_D
#print axioms PowerProducts.B6.six_balance_at
#print axioms PowerProducts.B6.six_exps
#print axioms PowerProducts.B6.six_nodup
#print axioms PowerProducts.B6.slide_pair_balance
#print axioms PowerProducts.B6.aPairs_D_const
#print axioms PowerProducts.B6.fold_pair_balance
#print axioms PowerProducts.B6.rot_sum
#print axioms PowerProducts.B6.fold_slider
#print axioms PowerProducts.B6.fold_trio
#print axioms PowerProducts.B6.ruler_gap
