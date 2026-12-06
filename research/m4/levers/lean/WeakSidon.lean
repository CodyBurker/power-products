import Mathlib

/-!
# Weak Sidon bound (M4 lever b1, scratch check; research/m4/levers/report.md §2.1)

A finite set `S` of naturals with no relation `a + b = c + d` among four *distinct* elements
("no zero-sum quad") has every positive difference value taken by at most two pairs, hence
`|S| (|S| - 1) ≤ 4 (max - min)`.  Applied to the prefixes of the sorted remainder this gives
`q_i ≥ q_1 + ⌈i(i-1)/4⌉`, the remainder bound `Sid_g` of lever b1.
-/

namespace M4Scratch

/-- No four distinct elements with `a + b = c + d`. -/
def NoQuad (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b ≠ c + d

/-- Pairs `(a, b)`, `a < b`, of elements of `S`. -/
def pairsLT (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2)

/-- Each difference value is taken by at most two pairs. -/
theorem fibre_le_two (S : Finset ℕ) (hS : NoQuad S) (d : ℕ) :
    ((pairsLT S).filter (fun p => p.2 - p.1 = d)).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
  simp only [pairsLT, Finset.mem_filter, Finset.mem_product] at hx hy hz
  obtain ⟨⟨⟨hx1, hx2⟩, hxl⟩, hxd⟩ := hx
  obtain ⟨⟨⟨hy1, hy2⟩, hyl⟩, hyd⟩ := hy
  obtain ⟨⟨⟨hz1, hz2⟩, hzl⟩, hzd⟩ := hz
  -- two pairs (u, u + d), (v, v + d) with u < v and v ≠ u + d give a quad
  have key : ∀ p ∈ S, ∀ q ∈ S, p < q → q ≠ p + d → p + d ∈ S → q + d ∈ S → False := by
    intro p hp q hq hpq hne hpd hqd
    exact hS p hp (q + d) hqd (p + d) hpd q hq (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  -- the three left ends are distinct; the right ends are left ends + d
  have ex : x.2 = x.1 + d := by omega
  have ey : y.2 = y.1 + d := by omega
  have ez : z.2 = z.1 + d := by omega
  have dpos : 0 < d := by omega
  have nx : x.1 ≠ y.1 := fun h => hxy (Prod.ext h (by omega))
  have ny : x.1 ≠ z.1 := fun h => hxz (Prod.ext h (by omega))
  have nz : y.1 ≠ z.1 := fun h => hyz (Prod.ext h (by omega))
  rw [ex] at hx2; rw [ey] at hy2; rw [ez] at hz2
  -- among three distinct left ends at most ... : order them and use `key` twice
  rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1 <;>
  rcases lt_trichotomy x.1 z.1 with h2 | h2 | h2 <;>
  rcases lt_trichotomy y.1 z.1 with h3 | h3 | h3 <;>
  first
  | omega
  | (by_cases e1 : y.1 = x.1 + d
     · exact key x.1 hx1 z.1 hz1 (by omega) (by omega) hx2 hz2
     · exact key x.1 hx1 y.1 hy1 h1 e1 hx2 hy2)
  | (by_cases e1 : z.1 = x.1 + d
     · exact key x.1 hx1 y.1 hy1 (by omega) (by omega) hx2 hy2
     · exact key x.1 hx1 z.1 hz1 h2 e1 hx2 hz2)
  | (by_cases e1 : x.1 = y.1 + d
     · exact key y.1 hy1 z.1 hz1 (by omega) (by omega) hy2 hz2
     · exact key y.1 hy1 x.1 hx1 (by omega) e1 hy2 hx2)
  | (by_cases e1 : z.1 = y.1 + d
     · exact key y.1 hy1 x.1 hx1 (by omega) (by omega) hy2 hx2
     · exact key y.1 hy1 z.1 hz1 h3 e1 hy2 hz2)
  | (by_cases e1 : x.1 = z.1 + d
     · exact key z.1 hz1 y.1 hy1 (by omega) (by omega) hz2 hy2
     · exact key z.1 hz1 x.1 hx1 (by omega) e1 hz2 hx2)
  | (by_cases e1 : y.1 = z.1 + d
     · exact key z.1 hz1 x.1 hx1 (by omega) (by omega) hz2 hx2
     · exact key z.1 hz1 y.1 hy1 (by omega) e1 hz2 hy2)

/-- `#pairs = C(|S|, 2)`. -/
theorem card_pairsLT (S : Finset ℕ) : 2 * (pairsLT S).card = S.card * (S.card - 1) := by
  have h := Finset.card_powersetCard 2 S
  have e : (pairsLT S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
    · intro p hp
      simp only [pairsLT, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (by omega)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto
    · intro p hp q hq hpq
      simp only [pairsLT, Finset.mem_filter] at hp hq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset ℕ) := hpq ▸ by simp
      have h2 : p.2 ∈ ({q.1, q.2} : Finset ℕ) := hpq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply Prod.ext <;> omega
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 ht.2
      rcases lt_or_gt_of_ne hab with h | h
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [pairsLT, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ht.1 (by simp), ht.1 (by simp)⟩, h⟩
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [pairsLT, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ht.1 (by simp), ht.1 (by simp)⟩, h⟩
  rw [e, h, Nat.choose_two_right]
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self S.card)

/-- **Weak Sidon bound.** `|S| (|S| - 1) ≤ 4 (M - m)` if all elements lie in `[m, M]`. -/
theorem weak_sidon (S : Finset ℕ) (hS : NoQuad S) (m M : ℕ) (hm : ∀ x ∈ S, m ≤ x)
    (hM : ∀ x ∈ S, x ≤ M) : S.card * (S.card - 1) ≤ 4 * (M - m) := by
  have himg : (pairsLT S).image (fun p => p.2 - p.1) ⊆ Finset.Icc 1 (M - m) := by
    intro d hd
    simp only [Finset.mem_image, pairsLT, Finset.mem_filter, Finset.mem_product] at hd
    obtain ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hd
    have := hm _ h1; have := hM _ h2
    simp only [Finset.mem_Icc]; omega
  have hle := Finset.card_le_mul_card_image (pairsLT S) 2
    (fun d _ => fibre_le_two S hS d)
  have hc := Finset.card_le_card himg
  simp only [Nat.card_Icc] at hc
  have := card_pairsLT S
  omega

end M4Scratch

#print axioms M4Scratch.weak_sidon
