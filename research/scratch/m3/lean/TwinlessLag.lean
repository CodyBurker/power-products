import PowerProducts.Twinless

/-!
# Twinless gap squares: lag variant and exact variant (node K), odd-key subadditivity (node C)

Scratch formalisation of `research/m3_proof.md` §2.5, Lemma 8 (node C) and Lemma 9 (node K).

* `cnt p t L` counts `x ∈ [t, t + L)` with `p x`; `card_filter_Ico_eq_cnt` relates it to the
  `Finset` count used in `PowerProducts/Twinless.lean`.
* **Lag hypothesis** `LagWindow P m d E`: `210 · #{x ∈ [m, m + L) : P x} ≤ d L + E` for every `L`.
  Windows start at `m` (= `g + 1`), not at an arbitrary `t`, and the constant is
  `E = e + 210 − d` with `e` the lag of the document (see the deviations below).
  `lagWindow_of_check` reduces it to `L ≤ 210` by periodicity, `scan_sound` to one Boolean pass.
* `lag_rank_bound`, `lag_sum_bound`: Lemma 9(c), sum form
  `105 k (k + 1) + k d m ≤ d Σ q + k (d + E)`.
* `lag_twinless_bound`: with `hull_packing`,
  `d lo + 105 k (k + 1) + 2 k d (g + 1) ≤ d (hi + 1) + k (d + E)` for every `k ≤ |T|`, i.e.
  `105 k² − β k ≤ d s`, `s = hi + 1 − lo`, `β = 105 + e − d (2g + 2)` (`lag_twinless_bound_int`).
* `exact_sum_bound`, `exact_twinless_bound`: the exact (greedy) bound `K_g` used by the threshold
  script on `[16122, 16817]`: `lo + k (2g + 2) + exc p (g+1) k N ≤ hi + 1`, where
  `exc p m k N = Σ_{L < N} (k − cnt p m (L + 1))` (truncated subtraction, computable).
* Concrete residue sets: `inR g ρ` (`R_g`), `inD g δ` (`D_g = R_g − R_g mod 210`), the tables
  `dG`, `EG`, `lagG`, `betaG`, and `lagWindow_D` (all ten windows, by `decide +kernel`).
* Node C: `oddKeys`, `card_oddKeys_append_le`, `card_oddKeys_flatten_le`, and
  `length_eq_card_oddKeys` (the leftover list of any key pairing, e.g. of `exists_key_pairs`,
  has exactly `#oddKeys` elements).
-/

namespace PowerProducts

/-! ## Counting -/

/-- `cnt p t L = #{x ∈ [t, t + L) : p x}`. -/
def cnt (p : ℕ → Bool) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => cnt p t L + if p (t + L) then 1 else 0

theorem card_filter_Ico_eq_cnt (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    ∀ L, ((Finset.Ico t (t + L)).filter P).card = cnt (fun x => decide (P x)) t L
  | 0 => by simp [cnt]
  | L + 1 => by
    rw [show t + (L + 1) = (t + L).succ by omega, Nat.Ico_succ_right_eq_insert_Ico (by omega),
      Finset.filter_insert, cnt, ← card_filter_Ico_eq_cnt P t L]
    by_cases h : P (t + L)
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

theorem cnt_add (p : ℕ → Bool) (t L₁ : ℕ) :
    ∀ L₂, cnt p t (L₁ + L₂) = cnt p t L₁ + cnt p (t + L₁) L₂
  | 0 => by simp [cnt]
  | L₂ + 1 => by
    rw [show L₁ + (L₂ + 1) = (L₁ + L₂) + 1 by omega, cnt, cnt, cnt_add p t L₁ L₂,
      show t + (L₁ + L₂) = t + L₁ + L₂ by omega]
    omega

theorem cnt_shift (p : ℕ → Bool) (hper : ∀ q, p (q + 210) = p q) (t : ℕ) :
    ∀ L, cnt p (t + 210) L = cnt p t L
  | 0 => rfl
  | L + 1 => by
    rw [cnt, cnt, cnt_shift p hper t L, show t + 210 + L = (t + L) + 210 by omega, hper]

/-! ## Lag hypothesis and its finite check -/

/-- **Lag hypothesis** (from the fixed start `m`): `210 #{x ∈ [m, m+L) : P x} ≤ d L + E`. -/
def LagWindow (P : ℕ → Prop) [DecidablePred P] (m d E : ℕ) : Prop :=
  ∀ L, 210 * ((Finset.Ico m (m + L)).filter P).card ≤ d * L + E

/-- One Boolean pass over `L + 1, …, L + n`, carrying the running count `c`. -/
def scan (p : ℕ → Bool) (t d E : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, L, c =>
    let c' := c + if p (t + L) then 1 else 0
    decide (210 * c' ≤ d * (L + 1) + E) && scan p t d E n (L + 1) c'

theorem scan_sound (p : ℕ → Bool) (t d E : ℕ) :
    ∀ n L, scan p t d E n L (cnt p t L) = true →
      ∀ j, 0 < j → j ≤ n → 210 * cnt p t (L + j) ≤ d * (L + j) + E
  | 0, _, _, j, h0, hj => by omega
  | n + 1, L, h, j, h0, hj => by
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    have e : cnt p t (L + 1) = cnt p t L + if p (t + L) then 1 else 0 := rfl
    rw [← e] at h
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · obtain rfl : j = 1 := by omega
      exact h.1
    · have := scan_sound p t d E n (L + 1) h.2 (j - 1) (by omega) (by omega)
      rwa [show L + 1 + (j - 1) = L + j by omega] at this

/-- **Finite check.** For a `210`-periodic `p` with `d` admissible values per period, the lag
inequality for all `L` follows from `L ≤ 210`. -/
theorem lag_of_check (p : ℕ → Bool) (hper : ∀ q, p (q + 210) = p q) (m d E : ℕ)
    (hd : cnt p m 210 = d) (hbase : ∀ L ≤ 210, 210 * cnt p m L ≤ d * L + E) :
    ∀ L, 210 * cnt p m L ≤ d * L + E := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.lt_or_ge 210 L with hL | hL
    · obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le hL.le
      have h1 := ih L' (by omega)
      rw [cnt_add, cnt_shift p hper, hd]
      nlinarith
    · exact hbase L hL

/-- `lag_of_check` with the base case given by one `scan`. -/
theorem lagWindow_of_scan (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ q, P (q + 210) ↔ P q) (m d E : ℕ)
    (hd : cnt (fun x => decide (P x)) m 210 = d)
    (hs : scan (fun x => decide (P x)) m d E 210 0 0 = true) : LagWindow P m d E := by
  intro L
  rw [card_filter_Ico_eq_cnt]
  refine lag_of_check _ (fun q => by simp [hper]) m d E hd (fun L hL => ?_) L
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · simp [cnt]
  · have := scan_sound _ m d E 210 0 hs L hL0 hL
    rwa [zero_add] at this

/-- The trivial lag window (no residue restriction): `d = 210`, `E = 0`. This is the bound
`q_i ≥ m + i` from distinctness alone. -/
theorem lagWindow_trivial (P : ℕ → Prop) [DecidablePred P] (m : ℕ) : LagWindow P m 210 0 := by
  intro L
  have h1 := Finset.card_filter_le (Finset.Ico m (m + L)) P
  rw [Nat.card_Ico] at h1
  omega

/-! ## Lemma 9(c): rank and sum bounds -/

/-- **Rank bound.** If `x ∈ S` is the `i`-th smallest element (`i = #{y ∈ S : y ≤ x}`), then
`210 i + d m ≤ d (x + 1) + E`, i.e. `d (x − m) ≥ 210 (i − 1) − e` with `e = E + d − 210`. -/
theorem lag_rank_bound (P : ℕ → Prop) [DecidablePred P] (m d E : ℕ)
    (hw : LagWindow P m d E) (S : Finset ℕ) (hS : ∀ q ∈ S, P q ∧ m ≤ q) (x : ℕ) (hx : m ≤ x) :
    210 * (S.filter (· ≤ x)).card + d * m ≤ d * (x + 1) + E := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hx
  have hsub : S.filter (· ≤ m + j) ⊆ (Finset.Ico m (m + (j + 1))).filter P := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have := hS y hy.1
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨this.2, by omega⟩, this.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := hw (j + 1)
  nlinarith

/-- **Lemma 9(c), sum form.** `105 k (k + 1) + k d m ≤ d Σ_{q ∈ S} q + k (d + E)`, `k = |S|`. -/
theorem lag_sum_bound (P : ℕ → Prop) [DecidablePred P] (m d E : ℕ)
    (hw : LagWindow P m d E) (S : Finset ℕ) (hS : ∀ q ∈ S, P q ∧ m ≤ q) :
    105 * S.card * (S.card + 1) + S.card * (d * m) ≤ d * ∑ q ∈ S, q + S.card * (d + E) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hSa := hS a (Finset.mem_insert_self a s)
    have h1 := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have h2 := lag_rank_bound P m d E hw (insert a s) hS a hSa.2
    have hf : (insert a s).filter (· ≤ a) = insert a s := by
      apply Finset.filter_true_of_mem
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_rfl
      · exact (hlt y hy).le
    rw [hf, Finset.card_insert_of_notMem has] at h2
    rw [Finset.card_insert_of_notMem has, Finset.sum_insert has]
    nlinarith

/-- Distinct second components of a list, as a `Finset`, keep length and sum. -/
theorem snd_toFinset_facts (T : List (ℕ × ℕ)) (hnd : (T.map Prod.snd).Nodup) :
    (T.map Prod.snd).toFinset.card = T.length ∧
      ∑ q ∈ (T.map Prod.snd).toFinset, q = (T.map Prod.snd).sum := by
  refine ⟨by rw [List.toFinset_card_of_nodup hnd, List.length_map], ?_⟩
  rw [List.sum_toFinset _ hnd, List.map_id']

theorem sum_map_hull (g : ℕ) (T : List (ℕ × ℕ)) :
    (T.map (fun s => s.2 + g + 1)).sum = (T.map Prod.snd).sum + T.length * (g + 1) := by
  induction T with
  | nil => simp
  | cons s T ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- **Lemma 9(b)+(c) (lag form), for the whole list.** Hulls `[a, a + q + g]` of gap-`g` squares
`(a, g, q)` (pairwise disjoint, ordered, inside `[lo, hi]`), distinct admissible `q ≥ g + 1`:
`d lo + 105 k (k + 1) + 2 k d (g + 1) ≤ d (hi + 1) + k (d + E)` with `k = |T|`. -/
theorem lag_twinless_bound_length (P : ℕ → Prop) [DecidablePred P] (d E g lo hi : ℕ)
    (hw : LagWindow P (g + 1) d E) (T : List (ℕ × ℕ)) (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2) :
    d * lo + 105 * T.length * (T.length + 1) + 2 * T.length * d * (g + 1) ≤
      d * (hi + 1) + T.length * (d + E) := by
  have hpack := hull_packing g hi T lo hlo hp hin
  rw [sum_map_hull] at hpack
  obtain ⟨hcard, hsum⟩ := snd_toFinset_facts T hnd
  have h1 := lag_sum_bound P (g + 1) d E hw (T.map Prod.snd).toFinset (by
    intro q hqS
    rw [List.mem_toFinset, List.mem_map] at hqS
    obtain ⟨s, hs, rfl⟩ := hqS
    exact hq s hs)
  rw [hcard, hsum] at h1
  have h3 := Nat.mul_le_mul_left d hpack
  nlinarith

/-- Every sublist of a family of hulls is again one: the bound for every `k ≤ |T|`. -/
theorem hulls_take (g lo hi : ℕ) (P : ℕ → Prop) (T : List (ℕ × ℕ)) (k : ℕ)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2) :
    (T.take k).Pairwise (fun s t => s.1 + s.2 + g < t.1) ∧
    (∀ s ∈ T.take k, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi) ∧
    ((T.take k).map Prod.snd).Nodup ∧ (∀ s ∈ T.take k, P s.2 ∧ g + 1 ≤ s.2) :=
  ⟨hp.sublist (List.take_sublist k T), fun s hs => hin s (List.mem_of_mem_take hs),
    hnd.sublist ((List.take_sublist k T).map _), fun s hs => hq s (List.mem_of_mem_take hs)⟩

/-- **Lemma 9(c), lag form**, for every `k ≤ |T|` (subtraction-free). -/
theorem lag_twinless_bound (P : ℕ → Prop) [DecidablePred P] (d E g lo hi : ℕ)
    (hw : LagWindow P (g + 1) d E) (T : List (ℕ × ℕ)) (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2)
    (k : ℕ) (hk : k ≤ T.length) :
    d * lo + 105 * k * (k + 1) + 2 * k * d * (g + 1) ≤ d * (hi + 1) + k * (d + E) := by
  obtain ⟨hp', hin', hnd', hq'⟩ := hulls_take g lo hi P T k hp hin hnd hq
  have := lag_twinless_bound_length P d E g lo hi hw (T.take k) hlo hp' hin' hnd' hq'
  rwa [List.length_take, Nat.min_eq_left hk] at this

/-- **Lemma 9(c), contrapositive.** -/
theorem lag_twinless_lt (P : ℕ → Prop) [DecidablePred P] (d E g lo hi : ℕ)
    (hw : LagWindow P (g + 1) d E) (T : List (ℕ × ℕ)) (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2)
    (k : ℕ) (hk : d * (hi + 1) + k * (d + E) < d * lo + 105 * k * (k + 1) + 2 * k * d * (g + 1)) :
    T.length < k := by
  by_contra hcon
  have := lag_twinless_bound P d E g lo hi hw T hlo hp hin hnd hq k (by omega)
  omega

/-- **Lemma 9(c) in the document's form** `105 k² − β k ≤ d s` (in `ℤ`), with
`e = E + d − 210` the lag, `β = 105 + e − d (2g + 2)` and `s = hi + 1 − lo`. -/
theorem lag_twinless_bound_int (P : ℕ → Prop) [DecidablePred P] (d E g lo hi : ℕ)
    (hw : LagWindow P (g + 1) d E) (T : List (ℕ × ℕ)) (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2)
    (k : ℕ) (hk : k ≤ T.length) :
    105 * (k : ℤ) ^ 2 - (105 + ((E : ℤ) + d - 210) - d * (2 * g + 2)) * k ≤
      d * ((hi : ℤ) + 1 - lo) := by
  have := lag_twinless_bound P d E g lo hi hw T hlo hp hin hnd hq k hk
  have h : ((d * lo + 105 * k * (k + 1) + 2 * k * d * (g + 1) : ℕ) : ℤ) ≤
      ((d * (hi + 1) + k * (d + E) : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at h
  nlinarith

end PowerProducts
