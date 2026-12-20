import LN.Counting

/-!
# C6 — foundational identities of the uniform count repairs (Agent C, adjustment 6)

* `coinSquare`: the piece `(p²)^e · 2^(e+2) = p^(e−2) · (2p)^(e+2)`; with `e = q ± 4`, `q = p²`,
  the four numbers `q, e − 2, e, e + 2` are four consecutive odd numbers (two dominoes of a run).
* `twoTriple`: the zero-sum tile `{x, 2 ‖ x + 2}` (the number 2 as an exponent, with any domino).
* `even_odd_count_of_ssum_zero`: a zero-sum tile contains an even number of odd exponents
  (the parity principle behind the choice of the loose exponent).
* `exists_base_off_frame`: for `n ≡ 1 (mod 4)` EVERY solution has a base that is not a frame base
  (odd part `> N/4`): a cross-column identity such as the square is unavoidable.
-/

namespace PowerProducts.C6

open PowerProducts PowerProducts.TileFrame

/-- The coin square: `p²` carries `e`, the cells `p` and `2p` carry `e − 2` and `e + 2`. -/
def coinSquare (p e : ℕ) : Piece := ⟨[(p ^ 2, e)], [(p, e - 2), (2 * p, e + 2)], e + 2, 0⟩

theorem coinSquare_valid (p e : ℕ) (he : 2 ≤ e) : (coinSquare p e).Valid := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  simp only [coinSquare, Piece.Valid, prodPow_cons, prodPow_nil, Nat.add_sub_cancel]
  rw [mul_pow, ← pow_mul]
  ring

@[simp] theorem coinSquare_excess (p e : ℕ) : (coinSquare p e).excess = -((e : ℤ) + 2) := by
  simp [coinSquare, Piece.excess]

theorem coinSquare_cells (p e : ℕ) : (coinSquare p e).cells = [p ^ 2, p, 2 * p] := rfl

theorem coinSquare_exps (p e : ℕ) : (coinSquare p e).exps = [e, e - 2, e + 2] := rfl

/-- upward form: the exponents of the coin square at `e = q + 4` together with `q` are
`q, q + 2, q + 4, q + 6`. -/
theorem coinSquare_exps_up (p q : ℕ) : (coinSquare p (q + 4)).exps = [q + 4, q + 2, q + 6] := rfl

/-- downward form: at `e = q − 4` they are `q − 6, q − 4, q − 2` (written with `q = r + 6`). -/
theorem coinSquare_exps_down (p r : ℕ) : (coinSquare p (r + 2)).exps = [r + 2, r, r + 4] := rfl

/-- The 2-triple: any domino `{x, x + 2}` with the exponent `2`. -/
def twoTriple (x : ℕ) : List (ℕ × Bool) := [(x, true), (x + 2, false), (2, true)]

theorem twoTriple_ssum (x : ℕ) : ssum (twoTriple x) = 0 := by
  simp [twoTriple, ssum, sgn]

theorem twoTriple_D (x : ℕ) : wsum 0 (twoTriple x) = 2 - (x : ℤ) := by
  simp [twoTriple, wsum, sgn]; ring

/-- **Parity principle.** The signed sum is congruent mod 2 to the number of odd entries. -/
theorem ssum_emod_two : ∀ es : List (ℕ × Bool),
    ssum es % 2 = ((es.countP fun en => en.1 % 2 = 1 : ℕ) : ℤ) % 2
  | [] => by simp [ssum]
  | (e, s) :: es => by
      have ih := ssum_emod_two es
      simp only [ssum, List.countP_cons, sgn]
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> cases s <;>
        simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
          Nat.zero_ne_one] <;> push_cast <;> omega

/-- A zero-sum tile has an even number of odd exponents. -/
theorem even_odd_count_of_ssum_zero (es : List (ℕ × Bool)) (h : ssum es = 0) :
    (es.countP fun en => en.1 % 2 = 1) % 2 = 0 := by
  have := ssum_emod_two es
  rw [h] at this
  omega

/-! ## The square is unavoidable for `n ≡ 1 (mod 4)` -/

theorem map_fst_sublist_flattenPairs : ∀ ps : List (ℕ × ℕ),
    (ps.map Prod.fst).Sublist (flattenPairs ps)
  | [] => by simp
  | (a, b) :: ps => by
      simp only [List.map_cons, flattenPairs_cons]
      exact ((map_fst_sublist_flattenPairs ps).cons b).cons_cons a

/-- For `n ≡ 1 (mod 4)` every solution of the original problem has a base outside the frame
(a base that is odd and `> N/4`, or `≡ 2 mod 4` and `> N/2`): by count alone, since the frame
has only `n − 1` cells. -/
theorem exists_base_off_frame (n : ℕ) (hn : n % 4 = 1) (s : Solution n) :
    ∃ pr ∈ s.lhs ++ s.rhs, pr.1 ∈ frameExps (2 * n) := by
  by_contra hcon
  push Not at hcon
  set bs := (s.lhs ++ s.rhs).map Prod.fst with hbs
  have hsub : bs.Sublist (flattenPairs (s.lhs ++ s.rhs)) := map_fst_sublist_flattenPairs _
  have hnd : bs.Nodup := s.nodup.sublist hsub
  have hlen : bs.length = n := by
    rw [hbs, List.length_map, List.length_append]; exact s.length
  have hin : bs ⊆ frameBases (2 * n) := by
    intro x hx
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hx
    have hmem : pr.1 ∈ flattenPairs (s.lhs ++ s.rhs) := hsub.subset hx
    have hrange := (s.mem_iff).1 hmem
    have hno := hcon pr hpr
    have := (bases_exps_perm (2 * n)).mem_iff (a := pr.1)
    rw [List.mem_append, List.mem_range'_1] at this
    rcases this.2 (by omega) with h | h
    · exact h
    · exact absurd h hno
  have hle := (List.subperm_of_subset hnd hin).length_le
  have := (card_bases_mod4 n).2.1 hn
  omega

end PowerProducts.C6

#print axioms PowerProducts.C6.coinSquare_valid
#print axioms PowerProducts.C6.twoTriple_ssum
#print axioms PowerProducts.C6.even_odd_count_of_ssum_zero
#print axioms PowerProducts.C6.exists_base_off_frame

namespace PowerProducts.C6

open PowerProducts PowerProducts.TileFrame

/-- A leftover exponent `e` alone on the cell `2^j` of column 1 (no zero sum needed there). -/
def crumbPiece (j e : ℕ) : Piece := ⟨[(2 ^ j, e)], [], 0, j * e⟩

theorem crumbPiece_valid (j e : ℕ) : (crumbPiece j e).Valid := by
  simp [crumbPiece, Piece.Valid, ← pow_mul]

@[simp] theorem crumbPiece_excess (j e : ℕ) : (crumbPiece j e).excess = (j : ℤ) * e := by
  simp [crumbPiece, Piece.excess]

/-- the same piece on the other side of the equation -/
def crumbPiece' (j e : ℕ) : Piece := ⟨[], [(2 ^ j, e)], j * e, 0⟩

theorem crumbPiece'_valid (j e : ℕ) : (crumbPiece' j e).Valid := by
  simp [crumbPiece', Piece.Valid, ← pow_mul]

@[simp] theorem crumbPiece'_excess (j e : ℕ) : (crumbPiece' j e).excess = -((j : ℤ) * e) := by
  simp [crumbPiece', Piece.excess]

/-- the coin square on the other side of the equation -/
def coinSquare' (p e : ℕ) : Piece := ⟨[(p, e - 2), (2 * p, e + 2)], [(p ^ 2, e)], 0, e + 2⟩

theorem coinSquare'_valid (p e : ℕ) (he : 2 ≤ e) : (coinSquare' p e).Valid := by
  have h := coinSquare_valid p e he
  simp only [coinSquare, coinSquare', Piece.Valid] at h ⊢
  exact h.symm

@[simp] theorem coinSquare'_excess (p e : ℕ) : (coinSquare' p e).excess = (e : ℤ) + 2 := by
  simp [coinSquare', Piece.excess]

end PowerProducts.C6

#print axioms PowerProducts.C6.crumbPiece_valid
#print axioms PowerProducts.C6.coinSquare'_valid
