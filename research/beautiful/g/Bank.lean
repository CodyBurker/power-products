import Mathlib

/-!
# The bank lemma of Design L-lite (Agent G)

An odd block quad `{x, x+6 | x+2, x+4}` laid on four consecutive cells of a column has a
position-independent 2-adic size in `{0, ±6, ±8, ±10}`, depending only on its internal order
(`blockQuad_sizes`). `bank`: `K ≥ 2` such quads reach every even integer of absolute value at
most `10K`. Together with a greedy pass (`greedy`), this replaces the coins 1, 2, 4 of Design L.
-/

namespace LiteG

/-- Sizes available to one odd block quad. -/
def coin (z : ℤ) : Prop := z = 0 ∨ z = 6 ∨ z = -6 ∨ z = 8 ∨ z = -8 ∨ z = 10 ∨ z = -10

/-- The 2-adic size of four signed values on positions 0, 1, 2, 3. -/
def sz4 (a b c d : ℤ) : ℤ := 0 * a + 1 * b + 2 * c + 3 * d

/-- The four orders of the odd block quad giving sizes 0, 6, 8, 10 (for every x). -/
theorem blockQuad_sizes (x : ℤ) :
    sz4 (-(x + 2)) x (x + 6) (-(x + 4)) = 0 ∧
    sz4 (-(x + 4)) x (x + 6) (-(x + 2)) = 6 ∧
    sz4 x (-(x + 2)) (-(x + 4)) (x + 6) = 8 ∧
    sz4 x (-(x + 4)) (-(x + 2)) (x + 6) = 10 := by
  unfold sz4; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Base case: two quads reach every even number in [-20, 20]. -/
theorem bank_two (t : ℤ) (ht : Even t) (h1 : -20 ≤ t) (h2 : t ≤ 20) :
    ∃ u v : ℤ, coin u ∧ coin v ∧ u + v = t := by
  obtain ⟨r, rfl⟩ := ht
  have : -10 ≤ r ∧ r ≤ 10 := by omega
  obtain ⟨hr1, hr2⟩ := this
  interval_cases r
  · exact ⟨-10, -10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨-8, -10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨-6, -10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨-6, -8, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨-6, -6, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨0, -10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨0, -8, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨0, -6, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨6, -10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨6, -8, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨0, 0, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨-6, 8, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨-6, 10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨0, 6, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨0, 8, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨0, 10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨6, 6, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨6, 8, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨6, 10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨8, 10, by simp [coin], by simp [coin], by norm_num⟩
  · exact ⟨10, 10, by simp [coin], by simp [coin], by norm_num⟩

/-- **Bank lemma.** For `K ≥ 2`, every even `t` with `|t| ≤ 10K` is a sum of `K` coins. -/
theorem bank (K : ℕ) (hK : 2 ≤ K) (t : ℤ) (ht : Even t) (hb : |t| ≤ 10 * K) :
    ∃ l : List ℤ, l.length = K ∧ (∀ z ∈ l, coin z) ∧ l.sum = t := by
  induction K, hK using Nat.le_induction generalizing t with
  | base =>
    obtain ⟨u, v, hu, hv, huv⟩ := bank_two t ht (by push_cast at hb; rw [abs_le] at hb; linarith)
      (by push_cast at hb; rw [abs_le] at hb; linarith)
    exact ⟨[u, v], rfl, by simp [hu, hv], by simp [huv]⟩
  | succ K hK ih =>
    push_cast at hb
    rw [abs_le] at hb
    by_cases h1 : 10 * (K : ℤ) < t
    · obtain ⟨l, hl, hc, hs⟩ := ih (t - 10) (by
        obtain ⟨r, rfl⟩ := ht; exact ⟨r - 5, by ring⟩) (by rw [abs_le]; constructor <;> linarith)
      exact ⟨10 :: l, by simp [hl], by
        intro z hz; simp at hz; rcases hz with rfl | hz
        · unfold coin; norm_num
        · exact hc z hz, by simp [hs]⟩
    · by_cases h2 : t < -10 * (K : ℤ)
      · obtain ⟨l, hl, hc, hs⟩ := ih (t + 10) (by
          obtain ⟨r, rfl⟩ := ht; exact ⟨r + 5, by ring⟩) (by rw [abs_le]; constructor <;> linarith)
        exact ⟨-10 :: l, by simp [hl], by
          intro z hz; simp at hz; rcases hz with rfl | hz
          · unfold coin; norm_num
          · exact hc z hz, by simp [hs]⟩
      · obtain ⟨l, hl, hc, hs⟩ := ih t ht (by rw [abs_le]; constructor <;> linarith)
        exact ⟨0 :: l, by simp [hl], by
          intro z hz; simp at hz; rcases hz with rfl | hz
          · unfold coin; norm_num
          · exact hc z hz, by simp [hs]⟩

/-- **Greedy lemma.** If every item is at most `B` plus the sum of the items after it, signs can be
chosen so that the signed sum of the list lies in `[-B, B]` (lists sorted largest first).
Stated for an arbitrary start `r` with `|r| ≤ B + sum`. -/
theorem greedy (B : ℤ) :
    ∀ (l : List ℤ), (∀ i (h : i < l.length), 0 ≤ l[i] ∧ l[i] ≤ B + (l.drop (i + 1)).sum) →
    ∀ r : ℤ, |r| ≤ B + l.sum → ∃ s : List ℤ, s.length = l.length ∧ (∀ e ∈ s, e = 1 ∨ e = -1) ∧
      |r + (List.zipWith (· * ·) s l).sum| ≤ B := by
  intro l
  induction l with
  | nil => intro _ r hr; exact ⟨[], rfl, by simp, by simpa using hr⟩
  | cons d l ih =>
    intro hl r hr
    have hd := hl 0 (by simp)
    have hd2 : d ≤ B + l.sum := by simpa using hd.2
    have hd1 : 0 ≤ d := by simpa using hd.1
    have hl' : ∀ i (h : i < l.length), 0 ≤ l[i] ∧ l[i] ≤ B + (l.drop (i + 1)).sum := by
      intro i h
      have := hl (i + 1) (by simp; omega)
      simpa using this
    have hsum0 : 0 ≤ l.sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (hl' i hi).1
    simp only [List.sum_cons] at hr
    -- choose the sign against r
    by_cases hr0 : 0 ≤ r
    · obtain ⟨s, hs1, hs2, hs3⟩ := ih hl' (r - d) (by
        rw [abs_le]; constructor
        · rw [abs_le] at hr; linarith [hd2]
        · rw [abs_le] at hr; linarith [hd1])
      refine ⟨-1 :: s, by simp [hs1], ?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | he
        · right; rfl
        · exact hs2 e he
      · simp only [List.zipWith_cons_cons, List.sum_cons]
        have : r + (-1 * d + (List.zipWith (· * ·) s l).sum) =
            r - d + (List.zipWith (· * ·) s l).sum := by ring
        rw [this]; exact hs3
    · obtain ⟨s, hs1, hs2, hs3⟩ := ih hl' (r + d) (by
        rw [abs_le]; constructor
        · rw [abs_le] at hr; linarith [hd1]
        · rw [abs_le] at hr; linarith [hd2])
      refine ⟨1 :: s, by simp [hs1], ?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | he
        · left; rfl
        · exact hs2 e he
      · simp only [List.zipWith_cons_cons, List.sum_cons]
        have : r + (1 * d + (List.zipWith (· * ·) s l).sum) =
            r + d + (List.zipWith (· * ·) s l).sum := by ring
        rw [this]; exact hs3

end LiteG
