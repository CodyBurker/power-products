import Mathlib

/-!
# T0-min ratio bounds (WP2; used by Lemma D of `research/proof_draft.md`)

A *T0-min* is 4^a·9^b·5^c·7^d; it is odd iff a = 0. Lemma D needs, for each parity class, that
consecutive elements above 10⁵ have ratio ≤ 1.1023, and every two-step ratio is ≤ 1.2003:

* `oddT0_next`, `evenT0_next` : for every t ≥ 10⁵ there is an element p with t < p ≤ 1.1023·t;
* `oddT0_two`,  `evenT0_two`  : … two elements t < p < q ≤ 1.2003·t.

(For real t ≥ 10⁵ apply these to ⌊t⌋.) This is the Lean version of
`research/scratch/t0_ratio_check.py`.

Proof: the odd class is closed under ×9 and the even class under ×4, so a covering property
on [L, mL) lifts to all t ≥ L (`cover_lift`). On [L, mL) it follows from an explicit sorted list
of class elements whose consecutive (resp. two-step) ratios are small (`chain1_cover`,
`chain2_cover`), checked by the kernel.
-/

namespace PowerProducts

/-- Odd T0-mins: 9^b·5^c·7^d. -/
def OddT0 (p : ℕ) : Prop := ∃ b c d : ℕ, p = 9 ^ b * 5 ^ c * 7 ^ d

/-- Even T0-mins: 4^(a+1)·9^b·5^c·7^d. -/
def EvenT0 (p : ℕ) : Prop := ∃ a b c d : ℕ, p = 4 ^ (a + 1) * 9 ^ b * 5 ^ c * 7 ^ d

theorem OddT0.mul9 {p : ℕ} : OddT0 p → OddT0 (9 * p) := by
  rintro ⟨b, c, d, rfl⟩; exact ⟨b + 1, c, d, by ring⟩

theorem EvenT0.mul4 {p : ℕ} : EvenT0 p → EvenT0 (4 * p) := by
  rintro ⟨a, b, c, d, rfl⟩; exact ⟨a + 1, b, c, d, by ring⟩

/-- Lifting: if `Q (t / m)` implies `Q t`, then `Q` on `[L, m·L)` gives `Q` on `[L, ∞)`. -/
theorem cover_lift (Q : ℕ → Prop) (m L : ℕ) (hm : 2 ≤ m) (hL : 0 < L) (hstep : ∀ t, L ≤ t / m → Q (t / m) → Q t)
    (hbase : ∀ t, L ≤ t → t < m * L → Q t) : ∀ t, L ≤ t → Q t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases h : t < m * L
    · exact hbase t ht h
    · have h1 : L ≤ t / m := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)
      have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h1; omega)
      have h2 : t / m < t := Nat.div_lt_self ht0 (by omega)
      exact hstep t h1 (ih _ h2 h1)

/-- One element in `(t, (num/den)·t]`. -/
def Next (P : ℕ → Prop) (num den t : ℕ) : Prop := ∃ p, P p ∧ t < p ∧ den * p ≤ num * t

/-- Two elements in `(t, (num/den)·t]`. -/
def Next2 (P : ℕ → Prop) (num den t : ℕ) : Prop :=
  ∃ p q, P p ∧ P q ∧ t < p ∧ p < q ∧ den * q ≤ num * t

theorem Next.lift {P : ℕ → Prop} {m num den : ℕ} (hm : 0 < m) (hP : ∀ p, P p → P (m * p))
    (t : ℕ) (h : Next P num den (t / m)) : Next P num den t := by
  obtain ⟨p, hp, h1, h2⟩ := h
  refine ⟨m * p, hP p hp, ?_, ?_⟩
  · have := Nat.lt_mul_div_succ t hm
    nlinarith
  · have := Nat.mul_div_le t m
    nlinarith

theorem Next2.lift {P : ℕ → Prop} {m num den : ℕ} (hm : 0 < m) (hP : ∀ p, P p → P (m * p))
    (t : ℕ) (h : Next2 P num den (t / m)) : Next2 P num den t := by
  obtain ⟨p, q, hp, hq, h1, h2, h3⟩ := h
  refine ⟨m * p, m * q, hP p hp, hP q hq, ?_, ?_, ?_⟩
  · have := Nat.lt_mul_div_succ t hm
    nlinarith
  · exact Nat.mul_lt_mul_of_pos_left h2 hm
  · have := Nat.mul_div_le t m
    nlinarith

/-- Chain check for one step: increasing, consecutive ratio ≤ num/den, last element ≥ M. -/
def chain1 (num den M : ℕ) : List ℕ → Bool
  | [] => false
  | [a] => decide (M ≤ a)
  | a :: b :: rest => decide (a < b) && decide (den * b ≤ num * a) && chain1 num den M (b :: rest)

/-- Chain check for two steps: increasing, two-step ratio ≤ num/den, second-to-last ≥ M. -/
def chain2 (num den M : ℕ) : List ℕ → Bool
  | [] => false
  | [_] => false
  | [a, _] => decide (M ≤ a)
  | a :: b :: c :: rest => decide (a < b) && decide (b < c) && decide (den * c ≤ num * a) &&
      chain2 num den M (b :: c :: rest)

theorem chain1_cover {P : ℕ → Prop} {num den M : ℕ} (hnd : den ≤ num) :
    ∀ (l : List ℕ) (a : ℕ), (∀ p ∈ a :: l, P p) → chain1 num den M (a :: l) = true →
      ∀ t, a ≤ t → t < M → Next P num den t
  | [], a, _, h, t, h1, h2 => by simp [chain1] at h; omega
  | b :: rest, a, hP, h, t, h1, h2 => by
    simp only [chain1, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hr⟩, hc⟩ := h
    by_cases ht : t < b
    · exact ⟨b, hP b (by simp), ht, by nlinarith⟩
    · exact chain1_cover hnd rest b (fun p hp => hP p (List.mem_cons_of_mem _ hp)) hc t
        (by omega) h2

theorem chain2_cover {P : ℕ → Prop} {num den M : ℕ} (hnd : den ≤ num) :
    ∀ (l : List ℕ) (a : ℕ), (∀ p ∈ a :: l, P p) → chain2 num den M (a :: l) = true →
      ∀ t, a ≤ t → t < M → Next2 P num den t
  | [], a, _, h, _, _, _ => by simp [chain2] at h
  | [_], a, _, h, t, h1, h2 => by simp [chain2] at h; omega
  | b :: c :: rest, a, hP, h, t, h1, h2 => by
    simp only [chain2, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hab, hbc⟩, hr⟩, hc⟩ := h
    by_cases ht : t < b
    · exact ⟨b, c, hP b (by simp), hP c (by simp), ht, hbc, by nlinarith⟩
    · exact chain2_cover hnd (c :: rest) b (fun p hp => hP p (List.mem_cons_of_mem _ hp)) hc t
        (by omega) h2

/-! ## The certificates -/

/-- Exponents (b, c, d) of the odd T0-mins from just below 10⁵ to just above 9·10⁵. -/
def oddExps : List (ℕ × ℕ × ℕ) := [(2, 2, 2), (1, 1, 4), (0, 6, 1), (0, 0, 6), (3, 2, 1), (2, 1, 3), (1, 6, 0), (1, 0, 5), (0, 5, 2), (4, 2, 0), (3, 1, 2), (2, 0, 4), (1, 5, 1), (0, 4, 3), (4, 1, 1), (3, 0, 3), (2, 5, 0), (1, 4, 2), (5, 1, 0), (0, 3, 4), (4, 0, 2), (2, 4, 1), (1, 3, 3), (0, 8, 0), (5, 0, 1), (0, 2, 5), (3, 4, 0), (2, 3, 2), (6, 0, 0), (1, 2, 4), (0, 7, 1), (0, 1, 6), (3, 3, 1), (2, 2, 3), (1, 7, 0), (1, 1, 5), (0, 6, 2), (4, 3, 0), (0, 0, 7), (3, 2, 2), (2, 1, 4), (1, 6, 1)]

/-- Exponents (a, b, c, d) of the even T0-mins 4^(a+1)·…, from just below 10⁵ to above 4·10⁵. -/
def evenExps : List (ℕ × ℕ × ℕ × ℕ) := [(1, 0, 3, 2), (2, 1, 2, 1), (0, 3, 1, 1), (5, 0, 2, 0), (3, 2, 1, 0), (1, 4, 0, 0), (2, 0, 1, 3), (0, 2, 0, 3), (0, 1, 5, 0), (3, 1, 0, 2), (6, 0, 0, 1), (0, 0, 4, 2), (1, 1, 3, 1), (4, 0, 3, 0), (2, 2, 2, 0), (0, 4, 1, 0), (1, 0, 2, 3), (2, 1, 1, 2), (0, 3, 0, 2), (5, 0, 1, 1), (3, 2, 0, 1), (6, 1, 0, 0), (2, 0, 0, 4), (0, 1, 4, 1), (3, 0, 4, 0), (1, 2, 3, 0), (0, 0, 3, 3), (1, 1, 2, 2), (4, 0, 2, 1), (2, 2, 1, 1), (0, 4, 0, 1), (5, 1, 1, 0), (3, 3, 0, 0), (1, 0, 1, 4), (2, 1, 0, 3), (2, 0, 5, 0), (5, 0, 0, 2), (0, 2, 4, 0), (0, 1, 3, 2), (3, 0, 3, 1), (1, 2, 2, 1), (4, 1, 2, 0), (2, 3, 1, 0), (0, 5, 0, 0), (0, 0, 2, 4), (1, 1, 1, 3), (1, 0, 6, 0), (4, 0, 1, 2), (2, 2, 0, 2), (5, 1, 0, 1), (8, 0, 0, 0), (1, 0, 0, 5), (2, 0, 4, 1), (0, 2, 3, 1), (3, 1, 3, 0), (1, 3, 2, 0), (0, 1, 2, 3), (0, 0, 7, 0), (3, 0, 2, 2), (1, 2, 1, 2), (4, 1, 1, 1), (2, 3, 0, 1), (7, 0, 1, 0), (5, 2, 0, 0), (0, 0, 1, 5), (1, 1, 0, 4), (1, 0, 5, 1), (4, 0, 0, 3), (2, 1, 4, 0), (0, 3, 3, 0), (2, 0, 3, 2), (0, 2, 2, 2), (3, 1, 2, 1), (1, 3, 1, 1)]

def oddVals : List ℕ := oddExps.map (fun e => 9 ^ e.1 * 5 ^ e.2.1 * 7 ^ e.2.2)

def evenVals : List ℕ := evenExps.map (fun e => 4 ^ (e.1 + 1) * 9 ^ e.2.1 * 5 ^ e.2.2.1 * 7 ^ e.2.2.2)

theorem oddVals_mem : ∀ p ∈ oddVals, OddT0 p := by
  intro p hp
  simp only [oddVals, List.mem_map] at hp
  obtain ⟨e, -, rfl⟩ := hp
  exact ⟨_, _, _, rfl⟩

theorem evenVals_mem : ∀ p ∈ evenVals, EvenT0 p := by
  intro p hp
  simp only [evenVals, List.mem_map] at hp
  obtain ⟨e, -, rfl⟩ := hp
  exact ⟨_, _, _, _, rfl⟩

theorem oddVals_head : oddVals = 99225 :: oddVals.tail := by decide +kernel
theorem evenVals_head : evenVals = 98000 :: evenVals.tail := by decide +kernel

theorem odd_chain1 : chain1 11023 10000 900000 oddVals = true := by decide +kernel
theorem odd_chain2 : chain2 12003 10000 900000 oddVals = true := by decide +kernel
theorem even_chain1 : chain1 11023 10000 400000 evenVals = true := by decide +kernel
theorem even_chain2 : chain2 12003 10000 400000 evenVals = true := by decide +kernel

/-! ## Main statements -/

theorem oddT0_next : ∀ t, 100000 ≤ t → Next OddT0 11023 10000 t := by
  refine cover_lift (Next OddT0 11023 10000) 9 100000 (by norm_num) (by norm_num) ?_ ?_
  · intro t _ h; exact Next.lift (by norm_num) (fun p hp => hp.mul9) t h
  · intro t h1 h2
    have hm := oddVals_mem
    have hc := odd_chain1
    rw [oddVals_head] at hm hc
    exact chain1_cover (by norm_num) _ _ hm hc t (by omega) (by omega)

theorem oddT0_two : ∀ t, 100000 ≤ t → Next2 OddT0 12003 10000 t := by
  refine cover_lift (Next2 OddT0 12003 10000) 9 100000 (by norm_num) (by norm_num) ?_ ?_
  · intro t _ h; exact Next2.lift (by norm_num) (fun p hp => hp.mul9) t h
  · intro t h1 h2
    have hm := oddVals_mem
    have hc := odd_chain2
    rw [oddVals_head] at hm hc
    exact chain2_cover (by norm_num) _ _ hm hc t (by omega) (by omega)

theorem evenT0_next : ∀ t, 100000 ≤ t → Next EvenT0 11023 10000 t := by
  refine cover_lift (Next EvenT0 11023 10000) 4 100000 (by norm_num) (by norm_num) ?_ ?_
  · intro t _ h; exact Next.lift (by norm_num) (fun p hp => hp.mul4) t h
  · intro t h1 h2
    have hm := evenVals_mem
    have hc := even_chain1
    rw [evenVals_head] at hm hc
    exact chain1_cover (by norm_num) _ _ hm hc t (by omega) (by omega)

theorem evenT0_two : ∀ t, 100000 ≤ t → Next2 EvenT0 12003 10000 t := by
  refine cover_lift (Next2 EvenT0 12003 10000) 4 100000 (by norm_num) (by norm_num) ?_ ?_
  · intro t _ h; exact Next2.lift (by norm_num) (fun p hp => hp.mul4) t h
  · intro t h1 h2
    have hm := evenVals_mem
    have hc := even_chain2
    rw [evenVals_head] at hm hc
    exact chain2_cover (by norm_num) _ _ hm hc t (by omega) (by omega)

end PowerProducts
