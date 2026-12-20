import LN.Families

/-!
# Paired fives: the local identity of `research/beautiful/PAIRED_FIVES.md` (Agent B6)

Two A-run (fold) triples with positive entries `(s, v)` and `(s + d, v − 2d)` have the sums
`b = s + v` and `b − d`.  Swap the sums; each triple is then off by `d`, in opposite directions;
repair with the first and the last pair of an arithmetic progression `x, x+d, x+2d, x+3d`:

    A = [s,     −(b − d), v,      x,      −(x + d)]
    B = [s + d, −b,       v − 2d, x + 3d, −(x + 2d)]

Conventions of `LN/Families.lean` / `LN/TileFrame.lean`: a block is a list of `(exponent, side)`
from the bottom cell upwards, `true` = left side = `+`; `ssum` is the signed sum, `wsum 0` the
torque `D`, `flipB` exchanges the two sides (`LN/Balance.lean`).

Proved here (hypothesis `2 * d ≤ v`, which makes the natural subtractions honest):

* `pairA_ssum`, `pairB_ssum`: both signed sums vanish;
* `pairA_D`, `pairB_D`: `D(A) = D(B) = v − s − x − 3d`;
* `pairB_flip_D`, `pair_balance`, `pair_balance_at`: turning `B` over negates its `D`, and the
  pair balances wherever the two tiles start;
* `pair_exps`: the ten exponents are a permutation of the exponents of the two triples
  `{s, v ‖ s + v}`, `{s + d, v − 2d ‖ s + v − d}` and of the progression `x, x+d, x+2d, x+3d`;
  `pair_nodup`: hence they are distinct whenever those ten numbers are;
* `fold_neighbours`: two neighbouring pairs of the A-run (`aPairs`) are `(s, v)`, `(s + 2, v − 4)`,
  i.e. the case `d = 2`;
* the numerical example of the note (`s = 45, v = 110, d = 2, x = 73`, `D = −14`).
-/

namespace PowerProducts.B6

open PowerProducts PowerProducts.TileFrame

/-- five `A = [s, −(b − d), v, x, −(x + d)]`, `b = s + v` -/
def pairA (s v d x : ℕ) : Block :=
  [(s, true), (s + v - d, false), (v, true), (x, true), (x + d, false)]

/-- five `B = [s + d, −b, v − 2d, x + 3d, −(x + 2d)]`, `b = s + v` -/
def pairB (s v d x : ℕ) : Block :=
  [(s + d, true), (s + v, false), (v - 2 * d, true), (x + 3 * d, true), (x + 2 * d, false)]

theorem pairA_length (s v d x : ℕ) : (pairA s v d x).length = 5 := rfl
theorem pairB_length (s v d x : ℕ) : (pairB s v d x).length = 5 := rfl

/-- the two fives with `v = v' + 2d` written without subtraction -/
theorem pairA_eq (s v' d x : ℕ) : pairA s (v' + 2 * d) d x =
    [(s, true), (s + v' + d, false), (v' + 2 * d, true), (x, true), (x + d, false)] := by
  have e : s + (v' + 2 * d) - d = s + v' + d := by omega
  simp [pairA, e]

theorem pairB_eq (s v' d x : ℕ) : pairB s (v' + 2 * d) d x =
    [(s + d, true), (s + v' + 2 * d, false), (v', true), (x + 3 * d, true), (x + 2 * d, false)] := by
  have e : s + (v' + 2 * d) = s + v' + 2 * d := by omega
  simp [pairB, e]

theorem pairA_ssum (s v d x : ℕ) (h : 2 * d ≤ v) : ssum (pairA s v d x) = 0 := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 * d := ⟨v - 2 * d, by omega⟩
  rw [pairA_eq]; simp [ssum, sgn]; ring

theorem pairB_ssum (s v d x : ℕ) (h : 2 * d ≤ v) : ssum (pairB s v d x) = 0 := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 * d := ⟨v - 2 * d, by omega⟩
  rw [pairB_eq]; simp [ssum, sgn]; ring

/-- `D(A) = v − s − x − 3d` -/
theorem pairA_D (s v d x : ℕ) (h : 2 * d ≤ v) :
    wsum 0 (pairA s v d x) = (v : ℤ) - s - x - 3 * d := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 * d := ⟨v - 2 * d, by omega⟩
  rw [pairA_eq]; simp [wsum, sgn]; ring

/-- `D(B) = v − s − x − 3d` -/
theorem pairB_D (s v d x : ℕ) (h : 2 * d ≤ v) :
    wsum 0 (pairB s v d x) = (v : ℤ) - s - x - 3 * d := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 * d := ⟨v - 2 * d, by omega⟩
  rw [pairB_eq]; simp [wsum, sgn]; ring

/-- the two fives have the same torque -/
theorem pair_same_D (s v d x : ℕ) (h : 2 * d ≤ v) :
    wsum 0 (pairA s v d x) = wsum 0 (pairB s v d x) := by
  rw [pairA_D s v d x h, pairB_D s v d x h]

/-- the sign flip: turning `B` over (same order) negates its torque and keeps its sum zero -/
theorem pairB_flip_D (s v d x : ℕ) (h : 2 * d ≤ v) :
    wsum 0 (flipB (pairB s v d x)) = -((v : ℤ) - s - x - 3 * d) := by
  rw [wsum_flipB, pairB_D s v d x h]

theorem pairB_flip_ssum (s v d x : ℕ) (h : 2 * d ≤ v) : ssum (flipB (pairB s v d x)) = 0 := by
  rw [ssum_flipB, pairB_ssum s v d x h, neg_zero]

/-- **the pair balances**: `D(A) + D(B turned over) = 0` -/
theorem pair_balance (s v d x : ℕ) (h : 2 * d ≤ v) :
    wsum 0 (pairA s v d x) + wsum 0 (flipB (pairB s v d x)) = 0 := by
  rw [pairA_D s v d x h, pairB_flip_D s v d x h]; ring

/-- … wherever the two tiles start (levels `i` and `j` of their columns) -/
theorem pair_balance_at (i j s v d x : ℕ) (h : 2 * d ≤ v) :
    wsum i (pairA s v d x) + wsum j (flipB (pairB s v d x)) = 0 := by
  have hb := pair_balance s v d x h
  rw [wsum_shift i, wsum_shift j, pairA_ssum s v d x h, pairB_flip_ssum s v d x h]
  linarith

/-- the ten exponents are those of the two triples and of the progression, permuted -/
theorem pair_exps (s v d x : ℕ) (h : 2 * d ≤ v) :
    (bexps [pairA s v d x, pairB s v d x]).Perm
      (bexps [tripleBlock s v, tripleBlock (s + d) (v - 2 * d)] ++ run x d 4) := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 * d := ⟨v - 2 * d, by omega⟩
  rw [pairA_eq, pairB_eq]
  have e1 : s + (v' + 2 * d) = s + v' + 2 * d := by omega
  have e2 : s + d + v' = s + v' + d := by omega
  have e3 : v' + 2 * d - 2 * d = v' := by omega
  have e4 : run x d 4 = [x, x + d, x + 2 * d, x + 3 * d] := by
    simp [run, List.range_succ, Nat.mul_comm]
  simp only [bexps, tripleBlock, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_cons, List.count_nil]
  ring

/-- distinctness is inherited: if the six exponents of the two triples and the four terms of the
progression are ten distinct numbers, so are the exponents of the two fives -/
theorem pair_nodup (s v d x : ℕ) (h : 2 * d ≤ v)
    (hn : (bexps [tripleBlock s v, tripleBlock (s + d) (v - 2 * d)] ++ run x d 4).Nodup) :
    (bexps [pairA s v d x, pairB s v d x]).Nodup :=
  (pair_exps s v d x h).nodup_iff.2 hn

/-- neighbours of the A-run are the case `d = 2`: the pairs `(s, v)` of `aPairs` advance by
`(+2, −4)` -/
theorem fold_neighbours (s0 vb k : ℕ) :
    aPairs s0 vb (k + 2) = (s0, vb + 4 * (k + 1)) :: (s0 + 2, vb + 4 * (k + 1) - 2 * 2) ::
      aPairs (s0 + 2 + 2) vb k := by
  have e : vb + 4 * (k + 1) - 2 * 2 = vb + 4 * k := by omega
  simp [aPairs, e]

/-! ## The example of the note: `s = 45, v = 110, d = 2, x = 73` -/

example : pairA 45 110 2 73 = [(45, true), (153, false), (110, true), (73, true), (75, false)] := by
  decide
example : pairB 45 110 2 73 = [(47, true), (155, false), (106, true), (79, true), (77, false)] := by
  decide
example : wsum 0 (pairA 45 110 2 73) = -14 := by decide
example : wsum 0 (pairB 45 110 2 73) = -14 := by decide
example : wsum 0 (pairA 45 110 2 73) + wsum 0 (flipB (pairB 45 110 2 73)) = 0 := by decide

end PowerProducts.B6

#print axioms PowerProducts.B6.pairA_ssum
#print axioms PowerProducts.B6.pairB_ssum
#print axioms PowerProducts.B6.pairA_D
#print axioms PowerProducts.B6.pairB_D
#print axioms PowerProducts.B6.pairB_flip_D
#print axioms PowerProducts.B6.pair_balance_at
#print axioms PowerProducts.B6.pair_exps
#print axioms PowerProducts.B6.pair_nodup
#print axioms PowerProducts.B6.fold_neighbours
