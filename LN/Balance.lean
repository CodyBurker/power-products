import LN.Columns

/-!
# Layer L (balance) and layer C (packing) in the frame (agent LN)

**Balance.** A *block* is a list of signed exponents (`List (ℕ × Bool)`); `D b = wsum 0 b`.
* `flipB b` (exchange the two sides) keeps the exponents and the zero sum and negates `D`.
* `apOrders x`: the 8 orders/sign patterns of the AP quad `{x, x+6 ‖ x+2, x+4}` with
  `D ∈ {0, ±6, ±8, ±10}` (Agent G's `blockQuad_sizes`).
* `balance_blocks`: blocks `bs` (largest `|D|` first, each `|D| ≤ 10K + Σ |D| of the later ones`)
  with `Σ D` even, plus `K ≥ 2` AP quads: some flips of the blocks and some orders of the quads
  have `Σ D = 0`. The proof is Agent G's `greedy` + `bank` (`research/beautiful/g/Bank.lean` on
  `exp/beauty-g`, copied below with attribution and adapted).

**Packing.** `headLen L` = 0, 5, 6, 3 for `L ≡ 0, 1, 2, 3 (mod 4)`; `packing`: for `L ≥ 3`,
`L = headLen L + 4q`; `blocksLen_head_quads`: a head block plus `q` quads fill height `L`.
-/

namespace PowerProducts.TileFrame

open PowerProducts

/-! ## Flipping a block -/

/-- exchange the two sides of a block -/
def flipB (b : List (ℕ × Bool)) : List (ℕ × Bool) := b.map fun p => (p.1, !p.2)

theorem wsum_flipB : ∀ (i : ℕ) (b : List (ℕ × Bool)), wsum i (flipB b) = -wsum i b
  | _, [] => by simp [flipB, wsum]
  | i, (e, s) :: b => by
      have ih := wsum_flipB (i + 1) b
      simp only [flipB, List.map_cons, wsum] at ih ⊢
      rw [ih]; cases s <;> simp [sgn] <;> ring

theorem ssum_flipB : ∀ b : List (ℕ × Bool), ssum (flipB b) = -ssum b
  | [] => by simp [flipB, ssum]
  | (e, s) :: b => by
      have ih := ssum_flipB b
      simp only [flipB, List.map_cons, ssum] at ih ⊢
      rw [ih]; cases s <;> simp [sgn] <;> ring

theorem exps_flipB (b : List (ℕ × Bool)) : (flipB b).map Prod.fst = b.map Prod.fst := by
  simp [flipB]

theorem length_flipB (b : List (ℕ × Bool)) : (flipB b).length = b.length := by simp [flipB]

/-- `b'` is `b` or `b` with the sides exchanged -/
def FlipOf (b b' : List (ℕ × Bool)) : Prop := b' = b ∨ b' = flipB b

/-! ## AP quads -/

/-- the four orders of the AP quad `{x, x+6 ‖ x+2, x+4}` with `D = 0, 6, 8, 10`, and their flips -/
def apOrders (x : ℕ) : List (List (ℕ × Bool)) :=
  let q0 := [(x + 2, false), (x, true), (x + 6, true), (x + 4, false)]
  let q6 := [(x + 4, false), (x, true), (x + 6, true), (x + 2, false)]
  let q8 := [(x, true), (x + 2, false), (x + 4, false), (x + 6, true)]
  let q10 := [(x, true), (x + 4, false), (x + 2, false), (x + 6, true)]
  [q0, q6, q8, q10, flipB q0, flipB q6, flipB q8, flipB q10]

theorem apOrders_spec (x : ℕ) : ∀ q ∈ apOrders x, ssum q = 0 ∧ q.length = 4 ∧
    (q.map Prod.fst).Perm [x, x + 2, x + 4, x + 6] := by
  intro q hq
  simp only [apOrders, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by simp [ssum, flipB, sgn] <;> ring, by simp [flipB], ?_⟩ <;>
    simp only [flipB, List.map_cons, List.map_nil] <;>
    rw [List.perm_iff_count] <;> intro a <;>
    simp only [List.count_cons, List.count_nil, beq_iff_eq] <;>
    split_ifs <;> omega

/-- the `D`-values available to one AP quad -/
def coin (z : ℤ) : Prop := z = 0 ∨ z = 6 ∨ z = -6 ∨ z = 8 ∨ z = -8 ∨ z = 10 ∨ z = -10

theorem apOrders_D (x : ℕ) (z : ℤ) (hz : coin z) : ∃ q ∈ apOrders x, wsum 0 q = z := by
  have e0 : wsum 0 [(x + 2, false), (x, true), (x + 6, true), (x + 4, false)] = 0 := by
    simp [wsum, sgn]; ring
  have e6 : wsum 0 [(x + 4, false), (x, true), (x + 6, true), (x + 2, false)] = 6 := by
    simp [wsum, sgn]; ring
  have e8 : wsum 0 [(x, true), (x + 2, false), (x + 4, false), (x + 6, true)] = 8 := by
    simp [wsum, sgn]; ring
  have e10 : wsum 0 [(x, true), (x + 4, false), (x + 2, false), (x + 6, true)] = 10 := by
    simp [wsum, sgn]; ring
  simp only [apOrders, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, wsum_flipB, e0, e6, e8, e10]
  unfold coin at hz
  omega

/-! ## Agent G's bank and greedy lemmas (copied from `exp/beauty-g:research/beautiful/g/Bank.lean`,
statement of `greedy` unchanged, `bank` with `coin` as above) -/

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

/-- **Bank lemma** (Agent G). For `K ≥ 2`, every even `t` with `|t| ≤ 10K` is a sum of `K` coins. -/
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

/-- **Greedy lemma** (Agent G, verbatim). -/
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
    simp only [List.sum_cons] at hr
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

/-! ## Orienting blocks -/

/-- Signs `s` (each `±1`) on the absolute sizes are realised by flips. -/
theorem orient : ∀ (bs : List (List (ℕ × Bool))) (s : List ℤ), s.length = bs.length →
    (∀ e ∈ s, e = 1 ∨ e = -1) →
    ∃ bs', List.Forall₂ FlipOf bs bs' ∧
      (bs'.map (wsum 0)).sum = (List.zipWith (· * ·) s (bs.map fun b => |wsum 0 b|)).sum
  | [], [], _, _ => ⟨[], List.Forall₂.nil, by simp⟩
  | b :: bs, e :: s, hl, he => by
      obtain ⟨bs', hf, hsum⟩ := orient bs s (by simpa using hl)
        (fun x hx => he x (List.mem_cons_of_mem _ hx))
      have he' := he e List.mem_cons_self
      by_cases h : e * |wsum 0 b| = wsum 0 b
      · refine ⟨b :: bs', List.Forall₂.cons (Or.inl rfl) hf, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons, hsum, h]
      · refine ⟨flipB b :: bs', List.Forall₂.cons (Or.inr rfl) hf, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons, hsum, wsum_flipB]
        congr 1
        rcases he' with rfl | rfl <;> rcases abs_choice (wsum 0 b) with hb | hb <;>
          rw [hb] at h ⊢ <;> simp at h ⊢
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Flips do not change the parity of `Σ D`. -/
theorem even_sub_of_flips : ∀ {bs bs' : List (List (ℕ × Bool))}, List.Forall₂ FlipOf bs bs' →
    Even ((bs'.map (wsum 0)).sum - (bs.map (wsum 0)).sum)
  | _, _, List.Forall₂.nil => by simp
  | b :: bs, b' :: bs', List.Forall₂.cons h hf => by
      obtain ⟨k, hk⟩ := even_sub_of_flips hf
      simp only [List.map_cons, List.sum_cons]
      rcases h with rfl | rfl
      · exact ⟨k, by linarith⟩
      · rw [wsum_flipB]; exact ⟨k - wsum 0 b, by linarith⟩

/-- **Balance layer.** Blocks `bs` with absolute sizes `|D|` in greedy order relative to the bound
`10K`, `Σ D` even, and `K ≥ 2` AP quads `{x, x+6 ‖ x+2, x+4}` (`x ∈ xs`): some flips `bs'` of the
blocks and some orders `qs` of the quads give `Σ D = 0`. -/
theorem balance_blocks (bs : List (List (ℕ × Bool))) (xs : List ℕ) (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < bs.length), |wsum 0 bs[i]| ≤
      10 * xs.length + ((bs.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hpar : Even (bs.map (wsum 0)).sum) :
    ∃ bs' qs, List.Forall₂ FlipOf bs bs' ∧ List.Forall₂ (fun x q => q ∈ apOrders x) xs qs ∧
      (bs'.map (wsum 0)).sum + (qs.map (wsum 0)).sum = 0 := by
  set l := bs.map fun b => |wsum 0 b|
  have hl : ∀ i (h : i < l.length), 0 ≤ l[i] ∧ l[i] ≤ (10 * xs.length : ℤ) + (l.drop (i + 1)).sum := by
    intro i h
    have h' : i < bs.length := by simpa [l] using h
    refine ⟨by simp [l], ?_⟩
    have := hg i h'
    simpa [l, List.map_drop] using this
  have hl0 : 0 ≤ l.sum := List.sum_nonneg (by simp [l])
  obtain ⟨s, hs1, hs2, hs3⟩ := greedy (10 * xs.length) l hl 0 (by simp; linarith)
  obtain ⟨bs', hf, hsum⟩ := orient bs s (by simpa [l] using hs1) hs2
  set t := (bs'.map (wsum 0)).sum
  have hte : Even t := by
    have := even_sub_of_flips hf
    obtain ⟨a, ha⟩ := this; obtain ⟨c, hc⟩ := hpar
    exact ⟨a + c, by linarith⟩
  have htb : |-t| ≤ 10 * (xs.length : ℤ) := by
    rw [abs_neg]; simpa [t, hsum, l] using hs3
  obtain ⟨cs, hcl, hcc, hcs⟩ := bank xs.length hK (-t) hte.neg (by simpa using htb)
  -- realise the coins by quad orders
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
  exact ⟨bs', qs, hf, hq, by rw [hqs, hcs]; ring⟩

/-! ## Packing -/

/-- head tile size for a column of height `L` -/
def headLen (L : ℕ) : ℕ := match L % 4 with
  | 0 => 0
  | 1 => 5
  | 2 => 6
  | _ => 3

/-- **Packing lemma.** A column of height `L ≥ 3` is a head tile plus quads. -/
theorem packing (L : ℕ) (hL : 3 ≤ L) : headLen L ≤ L ∧ (L - headLen L) % 4 = 0 := by
  unfold headLen
  have : L % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : L % 4 <;> simp <;> omega

theorem blocksLen_head_quads (L : ℕ) (hL : 3 ≤ L) (h : List (ℕ × Bool))
    (qs : List (List (ℕ × Bool))) (hh : h.length = headLen L) (hq : ∀ q ∈ qs, q.length = 4)
    (hn : qs.length = (L - headLen L) / 4) : blocksLen (h :: qs) = L := by
  have hp := packing L hL
  have hsum : (qs.map List.length).sum = 4 * qs.length := by
    rw [List.map_congr_left hq]; simp [mul_comm]
  simp only [blocksLen, List.map_cons, List.sum_cons, hsum, hh, hn]
  omega

end PowerProducts.TileFrame
