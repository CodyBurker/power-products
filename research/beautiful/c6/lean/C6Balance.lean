import LN.Balance

/-!
# C6 — the scale with a fixed offset (Agent C, adjustment 6)

`balance_blocks_offset`: the balance layer of the frame (`balance_blocks`, LN/Balance.lean) started
from a fixed imbalance `E` instead of `0`. `E` is the total 2-adic excess of pieces that are not
turned over: the leftovers on column 1 (`crumbPiece`, excess `j·e`) and the coin square
(excess `−(e+2)`). Hypotheses: the greedy order of the blocks as before, `|E| ≤ 10K + Σ|D|`, and
`Σ D + E` even.
-/

namespace PowerProducts.C6

open PowerProducts PowerProducts.TileFrame

theorem balance_blocks_offset (bs : List (List (ℕ × Bool))) (xs : List ℕ) (E : ℤ)
    (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < bs.length), |wsum 0 bs[i]| ≤
      10 * xs.length + ((bs.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : |E| ≤ 10 * xs.length + (bs.map fun b => |wsum 0 b|).sum)
    (hpar : Even ((bs.map (wsum 0)).sum + E)) :
    ∃ bs' qs, List.Forall₂ FlipOf bs bs' ∧ List.Forall₂ (fun x q => q ∈ apOrders x) xs qs ∧
      (bs'.map (wsum 0)).sum + (qs.map (wsum 0)).sum + E = 0 := by
  set l := bs.map fun b => |wsum 0 b|
  have hl : ∀ i (h : i < l.length), 0 ≤ l[i] ∧ l[i] ≤ (10 * xs.length : ℤ) + (l.drop (i + 1)).sum := by
    intro i h
    have h' : i < bs.length := by simpa [l] using h
    refine ⟨by simp [l], ?_⟩
    have := hg i h'
    simpa [l, List.map_drop] using this
  obtain ⟨s, hs1, hs2, hs3⟩ := greedy (10 * xs.length) l hl E hE
  obtain ⟨bs', hf, hsum⟩ := orient bs s (by simpa [l] using hs1) hs2
  set t := E + (bs'.map (wsum 0)).sum
  have hte : Even t := by
    have := even_sub_of_flips hf
    obtain ⟨a, ha⟩ := this; obtain ⟨c, hc⟩ := hpar
    exact ⟨a + c, by simp only [t]; linarith⟩
  have htb : |-t| ≤ 10 * (xs.length : ℤ) := by
    rw [abs_neg]; simpa [t, hsum, l] using hs3
  obtain ⟨cs, hcl, hcc, hcs⟩ := bank xs.length hK (-t) hte.neg (by simpa using htb)
  have key : ∀ (xs : List ℕ) (cs : List ℤ), cs.length = xs.length → (∀ z ∈ cs, coin z) →
      ∃ qs, List.Forall₂ (fun x q => q ∈ apOrders x) xs qs ∧ (qs.map (wsum 0)).sum = cs.sum := by
    intro xs
    induction xs with
    | nil => intro cs h _; cases cs with
      | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
      | cons _ _ => simp at h
    | cons x xs ih =>
      intro cs h hc
      cases cs with
      | nil => simp at h
      | cons z cs =>
        obtain ⟨qs, hq, hqs⟩ := ih cs (by simpa using h) (fun w hw => hc w (List.mem_cons_of_mem _ hw))
        obtain ⟨q, hq1, hq2⟩ := apOrders_D x z (hc z List.mem_cons_self)
        exact ⟨q :: qs, List.Forall₂.cons hq1 hq, by simp [hq2, hqs]⟩
  obtain ⟨qs, hq, hqs⟩ := key xs cs hcl hcc
  exact ⟨bs', qs, hf, hq, by rw [hqs, hcs]; simp only [t]; ring⟩

end PowerProducts.C6

#print axioms PowerProducts.C6.balance_blocks_offset
