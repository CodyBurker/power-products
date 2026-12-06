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
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]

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

/-! ## Exact (greedy) bound

The threshold script's exact `K_g(s)` is the largest `k` with `Σ_{i<k} (a_i + g + 1) ≤ s`, `a_i`
the admissible values `≥ g + 1` in increasing order. With `m = g + 1`,
`Σ_{i<k} (a_i − m) = Σ_{L ≥ 0} (k − cnt(m, L + 1))⁺`, which is the excess `exc` below; for any
`N` the truncated sum is a lower bound. -/

/-- `excAux p m k n L c = Σ_{j < n} (k − cnt p m (L + j + 1))` when `c = cnt p m L`; linear time. -/
def excAux (p : ℕ → Bool) (m k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, L, c =>
    let c' := c + if p (m + L) then 1 else 0
    (k - c') + excAux p m k n (L + 1) c'

theorem excAux_eq (p : ℕ → Bool) (m k : ℕ) :
    ∀ n L, excAux p m k n L (cnt p m L) = ∑ j ∈ Finset.range n, (k - cnt p m (L + j + 1))
  | 0, L => by simp [excAux]
  | n + 1, L => by
    have e : cnt p m (L + 1) = cnt p m L + if p (m + L) then 1 else 0 := rfl
    simp only [excAux]
    rw [← e, excAux_eq p m k n (L + 1), Finset.sum_range_succ']
    rw [show L + 0 + 1 = L + 1 by omega, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show L + 1 + j + 1 = L + (j + 1) + 1 by omega]

/-- **Exact sum bound.** For distinct admissible `q ≥ m` (the set `S`, `k = |S|`) and any `N`:
`Σ_{L<N} (k − #{x ∈ [m, m+L] : P x}) + k m ≤ Σ_{q ∈ S} q`. -/
theorem exact_sum_bound (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, P q ∧ m ≤ q) (N : ℕ) :
    ∑ L ∈ Finset.range N, (S.card - ((Finset.Ico m (m + (L + 1))).filter P).card) +
      S.card * m ≤ ∑ q ∈ S, q := by
  have step1 : ∀ L, S.card - ((Finset.Ico m (m + (L + 1))).filter P).card ≤
      ∑ q ∈ S, if m + L < q then 1 else 0 := by
    intro L
    rw [← Finset.card_filter]
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun q => m + L < q)
    have hsub : S.filter (fun q => ¬ (m + L < q)) ⊆ (Finset.Ico m (m + (L + 1))).filter P := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have := hS y hy.1
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨this.2, by omega⟩, this.1⟩
    have := Finset.card_le_card hsub
    omega
  have step2 : ∀ q ∈ S, (∑ L ∈ Finset.range N, if m + L < q then 1 else 0) + m ≤ q := by
    intro q hq
    rw [← Finset.card_filter]
    have hsub : (Finset.range N).filter (fun L => m + L < q) ⊆ Finset.range (q - m) := by
      intro L hL
      rw [Finset.mem_filter] at hL
      rw [Finset.mem_range]
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have := (hS q hq).2
    omega
  calc _ ≤ ∑ L ∈ Finset.range N, (∑ q ∈ S, if m + L < q then 1 else 0) + S.card * m :=
        Nat.add_le_add_right (Finset.sum_le_sum (fun L _ => step1 L)) _
    _ = ∑ q ∈ S, ((∑ L ∈ Finset.range N, if m + L < q then 1 else 0) + m) := by
        rw [Finset.sum_comm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ q ∈ S, q := Finset.sum_le_sum step2

/-- **Exact twinless bound** (the greedy `K_g` of the threshold script), for every `k ≤ |T|` and
every `N`: `lo + k (2g + 2) + exc ≤ hi + 1`, `exc = excAux p (g+1) k N 0 0`. -/
theorem exact_twinless_bound (P : ℕ → Prop) [DecidablePred P] (g lo hi : ℕ)
    (T : List (ℕ × ℕ)) (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2)
    (k : ℕ) (hk : k ≤ T.length) (N : ℕ) :
    lo + k * (2 * g + 2) + excAux (fun x => decide (P x)) (g + 1) k N 0 0 ≤ hi + 1 := by
  obtain ⟨hp', hin', hnd', hq'⟩ := hulls_take g lo hi P T k hp hin hnd hq
  have hlen : (T.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  have hpack := hull_packing g hi (T.take k) lo hlo hp' hin'
  rw [sum_map_hull, hlen] at hpack
  obtain ⟨hcard, hsum⟩ := snd_toFinset_facts (T.take k) hnd'
  rw [hlen] at hcard
  have h1 := exact_sum_bound P (g + 1) ((T.take k).map Prod.snd).toFinset (by
    intro q hqS
    rw [List.mem_toFinset, List.mem_map] at hqS
    obtain ⟨s, hs, rfl⟩ := hqS
    exact hq' s hs) N
  rw [hcard, hsum] at h1
  have he : excAux (fun x => decide (P x)) (g + 1) k N 0 0 =
      ∑ L ∈ Finset.range N, (k - ((Finset.Ico (g + 1) (g + 1 + (L + 1))).filter P).card) := by
    have := excAux_eq (fun x => decide (P x)) (g + 1) k N 0
    rw [show cnt (fun x => decide (P x)) (g + 1) 0 = 0 from rfl] at this
    rw [this]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    rw [card_filter_Ico_eq_cnt, zero_add]
  rw [he]
  have : k * (2 * g + 2) = k * (g + 1) + k * (g + 1) := by ring
  omega

/-! ## The concrete residue sets `R_g`, `D_g` (Lemma 9(a)) -/

/-- `x` is rough (coprime to `210`). -/
def roughB (x : ℕ) : Bool := Nat.gcd x 210 == 1

/-- `ρ ∈ R_g`: no rough residue among `ρ + 1, …, ρ + g − 1` (mod 210). -/
def inR (g ρ : ℕ) : Bool := (List.range' 1 (g - 1)).all fun t => !roughB ((ρ + t) % 210)

/-- `δ ∈ D_g = R_g − R_g (mod 210)`. -/
def inD (g δ : ℕ) : Bool := (List.range 210).any fun a => inR g a && inR g ((a + δ) % 210)

/-- The admissible `q` for gap `g`: `q mod 210 ∈ D_g`. -/
def PD (g q : ℕ) : Prop := inD g (q % 210) = true

instance (g : ℕ) : DecidablePred (PD g) := fun _ => inferInstanceAs (Decidable (_ = true))

theorem inR_iff (g ρ : ℕ) :
    inR g ρ = true ↔ ∀ t, 1 ≤ t → t < g → ¬ Nat.Coprime ((ρ + t) % 210) 210 := by
  simp only [inR, roughB, List.all_eq_true, List.mem_range'_1, Bool.not_eq_true',
    beq_eq_false_iff_ne, Nat.Coprime]
  constructor
  · intro h t h1 h2; exact h t ⟨h1, by omega⟩
  · intro h t ht; exact h t ht.1 (by omega)

/-- `D_g` as in the document: `δ = (b − a) mod 210` with `a, b ∈ R_g`. -/
theorem inD_iff (g δ : ℕ) (hδ : δ < 210) :
    inD g δ = true ↔ ∃ a b, a < 210 ∧ b < 210 ∧ inR g a = true ∧ inR g b = true ∧
      (b + 210 - a) % 210 = δ := by
  simp only [inD, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    exact ⟨a, (a + δ) % 210, ha, Nat.mod_lt _ (by norm_num), h1, h2, by omega⟩
  · rintro ⟨a, b, ha, hb, h1, h2, h⟩
    refine ⟨a, ha, h1, ?_⟩
    rwa [show (a + δ) % 210 = b by omega]

theorem PD_periodic (g q : ℕ) : PD g (q + 210) ↔ PD g q := by
  simp [PD, Nat.add_mod_right]

/-- `d_g = |D_g|`. -/
def dG : ℕ → ℕ
  | 6 => 191 | 7 => 47 | 8 => 29 | 9 => 9 | 10 => 3 | _ => 210

/-- `E_g = e_g + 210 − d_g` (the constant of `LagWindow`). -/
def EG : ℕ → ℕ
  | 6 => 682 | 7 => 1254 | 8 => 876 | 9 => 594 | 10 => 204 | _ => 0

/-- The lag `e_g` of the document's table. -/
def lagG : ℕ → ℤ
  | 6 => 663 | 7 => 1091 | 8 => 695 | 9 => 393 | 10 => -3 | _ => 0

/-- `β_g = 105 + e_g − d_g (2g + 2)`. -/
def betaG (g : ℕ) : ℤ := 105 + lagG g - dG g * (2 * g + 2)

/-- The table of Lemma 9(a): `|R_g|`, `|D_g|`, `e_g`, `β_g` for `g = 1, …, 10`. -/
theorem table_D : ∀ g ∈ List.range' 1 10,
    cnt (inR g) 0 210 = [210, 162, 114, 81, 48, 30, 12, 8, 4, 2].getD (g - 1) 0 ∧
    cnt (fun x => inD g x) 0 210 = dG g ∧
    lagG g = (EG g : ℤ) + dG g - 210 ∧
    betaG g = [-735, -1155, -1575, -1995, -2415, -1906, 444, 278, 318, 36].getD (g - 1) 0 := by
  decide +kernel

/-- `D_g = ℤ/210` for `g ≤ 5` (no residue restriction). -/
theorem inD_small : ∀ g ∈ List.range' 1 5, ∀ δ ∈ List.range 210, inD g δ = true := by
  decide +kernel

theorem windows_check : ∀ g ∈ List.range' 1 10,
    cnt (fun x => decide (PD g x)) (g + 1) 210 = dG g ∧
    scan (fun x => decide (PD g x)) (g + 1) (dG g) (EG g) 210 0 0 = true := by
  decide +kernel

/-- **Lemma 9(a), lag check** (all windows of all lengths, from `g + 1`). -/
theorem lagWindow_D (g : ℕ) (h1 : 1 ≤ g) (h10 : g ≤ 10) :
    LagWindow (PD g) (g + 1) (dG g) (EG g) := by
  have h := windows_check g (by rw [List.mem_range'_1]; omega)
  exact lagWindow_of_scan (PD g) (PD_periodic g) (g + 1) (dG g) (EG g) h.1 h.2

/-- Bitmasks of `D_g` (bit `r` set iff `r ∈ D_g`), for cheap evaluation downstream. -/
def maskD : ℕ → ℕ
  | 6 => 1594082539857016175627638561366005830911001056313023118429913055
  | 7 => 1446194366298209308500759551493655564944847880701757560371346959
  | 8 => 1237241958531370940691976410633606239309455975370275424321960967
  | 9 => 824158349449329637568583808109473769768574860436349875405207555
  | 10 => 401734511064747568885490523085290650630550748445698208829441
  | _ => 1645504557321206042154969182557350504982735865633579863348609023

theorem maskD_check : ∀ g ∈ List.range' 1 10, ∀ r ∈ List.range 210,
    inD g r = (maskD g).testBit r := by
  decide +kernel

theorem PD_iff_mask (g q : ℕ) (h1 : 1 ≤ g) (h10 : g ≤ 10) :
    PD g q ↔ (maskD g).testBit (q % 210) = true := by
  rw [PD, maskD_check g (by rw [List.mem_range'_1]; omega) (q % 210)
    (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))]

/-! ## Lemma 9 for the concrete `D_g` -/

/-- **Lemma 9(c), lag form, concrete.** -/
theorem twinless_D_lag (g : ℕ) (h1 : 1 ≤ g) (h10 : g ≤ 10) (lo hi : ℕ) (T : List (ℕ × ℕ))
    (hlo : lo ≤ hi + 1) (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, PD g s.2 ∧ g + 1 ≤ s.2)
    (k : ℕ) (hk : k ≤ T.length) :
    dG g * lo + 105 * k * (k + 1) + 2 * k * dG g * (g + 1) ≤ dG g * (hi + 1) + k * (dG g + EG g) :=
  lag_twinless_bound (PD g) (dG g) (EG g) g lo hi (lagWindow_D g h1 h10) T hlo hp hin hnd hq k hk

/-- **Lemma 9(c), document form, concrete:** `105 k² − β_g k ≤ d_g s`, `s = hi + 1 − lo`. -/
theorem twinless_D_lag_int (g : ℕ) (h1 : 1 ≤ g) (h10 : g ≤ 10) (lo hi : ℕ) (T : List (ℕ × ℕ))
    (hlo : lo ≤ hi + 1) (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, PD g s.2 ∧ g + 1 ≤ s.2)
    (k : ℕ) (hk : k ≤ T.length) :
    105 * (k : ℤ) ^ 2 - betaG g * k ≤ dG g * ((hi : ℤ) + 1 - lo) := by
  have h := lag_twinless_bound_int (PD g) (dG g) (EG g) g lo hi (lagWindow_D g h1 h10) T hlo hp
    hin hnd hq k hk
  have hl := (table_D g (by rw [List.mem_range'_1]; omega)).2.2.1
  rw [betaG, hl]
  exact h

/-- **Lemma 9, exact (greedy) form, concrete**, with the bitmask predicate. -/
theorem twinless_D_exact (g : ℕ) (h1 : 1 ≤ g) (h10 : g ≤ 10) (lo hi : ℕ) (T : List (ℕ × ℕ))
    (hlo : lo ≤ hi + 1) (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, PD g s.2 ∧ g + 1 ≤ s.2)
    (k : ℕ) (hk : k ≤ T.length) (N : ℕ) :
    lo + k * (2 * g + 2) + excAux (fun x => (maskD g).testBit (x % 210)) (g + 1) k N 0 0 ≤
      hi + 1 := by
  have h := exact_twinless_bound (PD g) g lo hi T hlo hp hin hnd hq k hk N
  have he : (fun x => decide (PD g x)) = (fun x => (maskD g).testBit (x % 210)) := by
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact PD_iff_mask g x h1 h10
  rwa [he] at h

/-- Example (the exact bound is cheap to evaluate): at `A₀ = 16122` the span is `s = 13536`, and
for `g = 6` no `146` hulls fit: `K_6(13536) ≤ 145` (the lag form only gives `≤ 148`). -/
example : 13536 < 146 * (2 * 6 + 2) +
    excAux (fun x => (maskD 6).testBit (x % 210)) (6 + 1) 146 13536 0 0 := by
  decide +kernel

/-! ## Node C: odd-key subadditivity (Lemma 8) -/

section OddKeys

variable {α β : Type*} [DecidableEq β]

/-- The keys with odd multiplicity in `l`. -/
def oddKeys (l : List β) : Finset β := l.toFinset.filter (fun b => l.count b % 2 = 1)

theorem mem_oddKeys {l : List β} {b : β} : b ∈ oddKeys l ↔ l.count b % 2 = 1 := by
  rw [oddKeys, Finset.mem_filter, List.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨List.count_pos_iff.1 (by omega), h⟩

theorem oddKeys_perm {l₁ l₂ : List β} (h : l₁.Perm l₂) : oddKeys l₁ = oddKeys l₂ := by
  ext b
  rw [mem_oddKeys, mem_oddKeys, h.count_eq]

theorem oddKeys_append_subset (l₁ l₂ : List β) :
    oddKeys (l₁ ++ l₂) ⊆ oddKeys l₁ ∪ oddKeys l₂ := by
  intro b hb
  rw [mem_oddKeys, List.count_append] at hb
  rw [Finset.mem_union, mem_oddKeys, mem_oddKeys]
  omega

/-- **Lemma 8 (two categories).** -/
theorem card_oddKeys_append_le (l₁ l₂ : List β) :
    (oddKeys (l₁ ++ l₂)).card ≤ (oddKeys l₁).card + (oddKeys l₂).card :=
  (Finset.card_le_card (oddKeys_append_subset l₁ l₂)).trans (Finset.card_union_le _ _)

/-- **Lemma 8.** `T ≤ Σ_i T(C_i)` for a split of the rest into categories `C_i`. -/
theorem card_oddKeys_flatten_le (L : List (List β)) :
    (oddKeys L.flatten).card ≤ (L.map (fun l => (oddKeys l).card)).sum := by
  induction L with
  | nil => simp [oddKeys]
  | cons l L ih =>
    rw [List.flatten_cons, List.map_cons, List.sum_cons]
    exact (card_oddKeys_append_le _ _).trans (Nat.add_le_add_left ih _)

/-- Keyed form (keys = shapes): `T(l₁ ++ l₂) ≤ T(l₁) + T(l₂)`. -/
theorem card_oddKeys_map_append_le (f : α → β) (l₁ l₂ : List α) :
    (oddKeys ((l₁ ++ l₂).map f)).card ≤ (oddKeys (l₁.map f)).card + (oddKeys (l₂.map f)).card := by
  rw [List.map_append]
  exact card_oddKeys_append_le _ _

theorem count_pairs_even (f : α → β) (b : β) :
    ∀ P : List (α × α), (∀ p ∈ P, f p.1 = f p.2) →
      ((P.flatMap (fun p => [p.1, p.2])).map f).count b % 2 = 0
  | [], _ => by simp
  | p :: P, h => by
    have ih := count_pairs_even f b P (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p List.mem_cons_self
    rw [List.flatMap_cons, List.map_append, List.count_append]
    simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, hp]
    split_ifs <;> omega

/-- The leftovers of any key pairing (e.g. from `exists_key_pairs`) are exactly one per odd key:
`|L| = #oddKeys`. So the twinless count `T` of the document is `(oddKeys (rest.map shape)).card`. -/
theorem length_eq_card_oddKeys (f : α → β) (l : List α) (P : List (α × α)) (L : List α)
    (hperm : l.Perm (P.flatMap (fun p => [p.1, p.2]) ++ L)) (hkey : ∀ p ∈ P, f p.1 = f p.2)
    (hnd : (L.map f).Nodup) : L.length = (oddKeys (l.map f)).card := by
  rw [oddKeys_perm (hperm.map f), List.map_append]
  have : oddKeys ((P.flatMap (fun p => [p.1, p.2])).map f ++ L.map f) = (L.map f).toFinset := by
    ext b
    rw [mem_oddKeys, List.count_append, List.mem_toFinset]
    have h1 := count_pairs_even f b P hkey
    have h2 := List.nodup_iff_count_le_one.1 hnd b
    rw [← List.count_pos_iff]
    omega
  rw [this, List.toFinset_card_of_nodup hnd, List.length_map]

end OddKeys

#print axioms lag_twinless_bound
#print axioms lag_twinless_bound_int
#print axioms exact_twinless_bound
#print axioms lagWindow_D
#print axioms table_D
#print axioms twinless_D_lag
#print axioms twinless_D_lag_int
#print axioms twinless_D_exact
#print axioms card_oddKeys_flatten_le
#print axioms length_eq_card_oddKeys

end PowerProducts
