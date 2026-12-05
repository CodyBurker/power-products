import PowerProducts.Holes

/-!
# Squares from pairs (WP3 tools)

* `pairsToSquares`: consecutive pairs `(x, x + d), (y, y + d)` of a list of pairs with a common
  difference form additive squares `x + (y + d) = (x + d) + y`; the squares cover exactly the
  pairs' elements (`pairsToSquares_isSq`, `pairsToSquares_flat`).
-/

namespace PowerProducts

def pairList (pr : ℕ × ℕ) : List ℕ := [pr.1, pr.2]

def pairsToSquares : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | p1 :: p2 :: rest => (p1.1, p1.2, p2.1, p2.2) :: pairsToSquares rest
  | _ => []

theorem pairsToSquares_isSq (d : ℕ) :
    ∀ l : List (ℕ × ℕ), (∀ pr ∈ l, pr.2 = pr.1 + d) → ∀ q ∈ pairsToSquares l, IsSq q
  | [], _, q, hq => by simp [pairsToSquares] at hq
  | [_], _, q, hq => by simp [pairsToSquares] at hq
  | p1 :: p2 :: rest, h, q, hq => by
    simp only [pairsToSquares, List.mem_cons] at hq
    rcases hq with rfl | hq
    · have h1 := h p1 (by simp)
      have h2 := h p2 (by simp)
      simp only [IsSq]; omega
    · exact pairsToSquares_isSq d rest (fun pr hp => h pr (by simp [hp])) q hq

theorem pairsToSquares_flat :
    ∀ l : List (ℕ × ℕ), l.length % 2 = 0 → (pairsToSquares l).flatMap sqList = l.flatMap pairList
  | [], _ => rfl
  | [_], h => by simp at h
  | p1 :: p2 :: rest, h => by
    simp only [pairsToSquares, List.flatMap_cons, sqList, pairList]
    rw [pairsToSquares_flat rest (by simp at h; omega)]
    simp

end PowerProducts
