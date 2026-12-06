import Mathlib.Tactic

/-!
# Family pieces of the binary design (research/binary_pieces; scratch, not in the library)

Row Lc1 of `research/binary_sprint/GRAPH.md`. For every exponent family of E1's design
(`research/elegant/uniform.py` on `exp/elegant-proof`) this file gives

* a closed-form predicate `…P params x` (linear inequalities and congruences with literal moduli,
  so that `omega` can match a union of them against `mem_expList`),
* `…_cases`: `…P params x → ∃ index in range, x = one of the exponents of that group`
  (the arithmetic core, the *surjective direction*),
* `…_surj_of`: the same for an arbitrary list `l` that contains the exponents of every group
  (independent of how a layout orders or stores its groups),
* a concrete exponent list `…Exps` with `…_surj` (and `mem_…` / `…_iff` where they are free),
* `…_expP`: under range hypotheses every consumed exponent satisfies `ExpP n x`, the linear form
  of "x is an exponent" (`mem_expList` of `research/binary_cover/Cover.lean`, without the
  special clause).

No endpoint of E1 is hard-coded: ranges are parameters. Nothing here depends on other research
files (they cannot import each other); only Mathlib is imported.

Families
* `T1`  triples `{3a | a, 2a}`, `a` odd in `(lo, hi]`; variant `T1'` with one index `a₀` removed.
* `T2`  triples `{2s + D | s, s + D}`, `s` odd in `(lo, hi]`, `D = 2h`, `4 ∣ D`.
* `F`   fives `{y, y+4 | x, x+2, v}`, `y = y0 + 6i`, `x = x0 + 4i`, `v = v0 + 4i`, `i < J`;
        also the descending form `y = Y − 6i`, `x = X − 4i`, `v = V − 4i` of `uniform.py`.
* runs  odd runs, `V` runs (`≡ 2 mod 4`), rough runs (odd, not divisible by 3), and the dominoes
        and quads cut from them.
-/

namespace PowerProducts.BinaryPieces

/-! ## 0. The target predicate -/

/-- Linear form of "x is an exponent for `N = 2n`": odd in `(N/4, N]`, or `≡ 2 (mod 4)` in
`(N/2, N]`. (`mem_expList` has in addition the clauses `n % 4 = 2 ∧ x = 1` and `¬ special`.) -/
def ExpP (n x : ℕ) : Prop :=
  x ≤ 2 * n ∧ ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x))

/-- Odd numbers of `(lo, hi]`, increasing: a default index list. -/
def oddsIoc (lo hi : ℕ) : List ℕ := (List.range' (lo + 1) (hi - lo)).filter (fun a => a % 2 == 1)

theorem mem_oddsIoc {lo hi a : ℕ} : a ∈ oddsIoc lo hi ↔ a % 2 = 1 ∧ lo < a ∧ a ≤ hi := by
  simp only [oddsIoc, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  omega

theorem nodup_oddsIoc (lo hi : ℕ) : (oddsIoc lo hi).Nodup :=
  List.Nodup.filter _ List.nodup_range'

/-! ## 1. T1: triples `{3a | a, 2a}`, `a` odd in `(lo, hi]` -/

/-- The exponents consumed by T1 over the odd `a ∈ (lo, hi]`: the odd numbers of `(lo, hi]`,
the numbers `≡ 2 (mod 4)` of `(2lo, 2hi]`, the numbers `≡ 3 (mod 6)` of `(3lo, 3hi]`. -/
def T1P (lo hi x : ℕ) : Prop :=
  (x % 2 = 1 ∧ lo < x ∧ x ≤ hi) ∨ (x % 4 = 2 ∧ 2 * lo < x ∧ x ≤ 2 * hi) ∨
    (x % 6 = 3 ∧ 3 * lo < x ∧ x ≤ 3 * hi)

/-- **T1, surjective direction (arithmetic core).** -/
theorem t1_cases {lo hi x : ℕ} (h : T1P lo hi x) :
    ∃ a, a % 2 = 1 ∧ lo < a ∧ a ≤ hi ∧ (x = 3 * a ∨ x = a ∨ x = 2 * a) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨x, h1, h2, h3, Or.inr (Or.inl rfl)⟩
  · exact ⟨x / 2, by omega, by omega, by omega, by omega⟩
  · exact ⟨x / 3, by omega, by omega, by omega, by omega⟩

/-- Converse of `t1_cases`. -/
theorem t1P_of {lo hi a x : ℕ} (h1 : a % 2 = 1) (h2 : lo < a) (h3 : a ≤ hi)
    (hx : x = 3 * a ∨ x = a ∨ x = 2 * a) : T1P lo hi x := by
  unfold T1P
  omega

/-- **T1 for any list** that contains the three exponents of every triple. -/
theorem t1_surj_of {l : List ℕ} {lo hi : ℕ}
    (hl : ∀ a, a % 2 = 1 → lo < a → a ≤ hi → 3 * a ∈ l ∧ a ∈ l ∧ 2 * a ∈ l)
    {x : ℕ} (h : T1P lo hi x) : x ∈ l := by
  obtain ⟨a, h1, h2, h3, hx⟩ := t1_cases h
  obtain ⟨m3, m1, m2⟩ := hl a h1 h2 h3
  rcases hx with rfl | rfl | rfl <;> assumption

/-- The exponents of the T1 triples over an index list, group by group (`3a` first). -/
def t1Exps (as : List ℕ) : List ℕ := as.flatMap (fun a => [3 * a, a, 2 * a])

theorem mem_t1Exps {as : List ℕ} {x : ℕ} :
    x ∈ t1Exps as ↔ ∃ a ∈ as, x = 3 * a ∨ x = a ∨ x = 2 * a := by
  simp [t1Exps]

theorem length_t1Exps (as : List ℕ) : (t1Exps as).length = 3 * as.length := by
  simp [t1Exps, List.length_flatMap]
  omega

/-- **T1 surjectivity** for an index list that contains every odd `a ∈ (lo, hi]`. -/
theorem t1_surj {as : List ℕ} {lo hi : ℕ} (has : ∀ a, a % 2 = 1 → lo < a → a ≤ hi → a ∈ as)
    {x : ℕ} (h : T1P lo hi x) : x ∈ t1Exps as := by
  obtain ⟨a, h1, h2, h3, hx⟩ := t1_cases h
  exact mem_t1Exps.mpr ⟨a, has a h1 h2 h3, hx⟩

/-- T1 exactly, for an index list that is exactly the odd `a ∈ (lo, hi]`. -/
theorem t1_iff {as : List ℕ} {lo hi : ℕ} (has : ∀ a, a ∈ as ↔ a % 2 = 1 ∧ lo < a ∧ a ≤ hi)
    {x : ℕ} : x ∈ t1Exps as ↔ T1P lo hi x := by
  constructor
  · rw [mem_t1Exps]
    rintro ⟨a, ha, hx⟩
    obtain ⟨h1, h2, h3⟩ := (has a).mp ha
    exact t1P_of h1 h2 h3 hx
  · exact t1_surj (fun a h1 h2 h3 => (has a).mpr ⟨h1, h2, h3⟩)

/-- T1 over the default index list. -/
theorem t1_oddsIoc_iff {lo hi x : ℕ} : x ∈ t1Exps (oddsIoc lo hi) ↔ T1P lo hi x :=
  t1_iff (fun _ => mem_oddsIoc)

/-- **T1 exponents are exponents**: `(lo, hi] ⊆ (N/4, N/3]` in the form `n < 2lo + 2`,
`3hi ≤ 2n`. -/
theorem t1_expP {n lo hi x : ℕ} (hlo : n < 2 * lo + 2) (hhi : 3 * hi ≤ 2 * n)
    (h : T1P lo hi x) : ExpP n x := by
  unfold T1P at h
  unfold ExpP
  omega

/-! ### T1 with one index removed (interface v2: the triple of `a₀ = 3b²` is replaced by the
square gadget) -/

/-- T1 without the triple of the index `a0`. -/
def T1P' (lo hi a0 x : ℕ) : Prop :=
  (x % 2 = 1 ∧ lo < x ∧ x ≤ hi ∧ x ≠ a0) ∨ (x % 4 = 2 ∧ 2 * lo < x ∧ x ≤ 2 * hi ∧ x ≠ 2 * a0) ∨
    (x % 6 = 3 ∧ 3 * lo < x ∧ x ≤ 3 * hi ∧ x ≠ 3 * a0)

theorem t1'_cases {lo hi a0 x : ℕ} (h : T1P' lo hi a0 x) :
    ∃ a, a % 2 = 1 ∧ lo < a ∧ a ≤ hi ∧ a ≠ a0 ∧ (x = 3 * a ∨ x = a ∨ x = 2 * a) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨x, h1, h2, h3, h4, Or.inr (Or.inl rfl)⟩
  · exact ⟨x / 2, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨x / 3, by omega, by omega, by omega, by omega, by omega⟩

/-- Converse of `t1'_cases`. -/
theorem t1P'_of {lo hi a0 a x : ℕ} (h1 : a % 2 = 1) (h2 : lo < a) (h3 : a ≤ hi) (h4 : a ≠ a0)
    (hx : x = 3 * a ∨ x = a ∨ x = 2 * a) : T1P' lo hi a0 x := by
  unfold T1P'
  omega

/-- `T1P` splits into `T1P'` and the three exponents of the removed triple. -/
theorem t1P_iff_t1P' {lo hi a0 x : ℕ} (h1 : a0 % 2 = 1) (h2 : lo < a0) (h3 : a0 ≤ hi) :
    T1P lo hi x ↔ T1P' lo hi a0 x ∨ x = a0 ∨ x = 2 * a0 ∨ x = 3 * a0 := by
  unfold T1P T1P'
  omega

theorem t1'_surj_of {l : List ℕ} {lo hi a0 : ℕ}
    (hl : ∀ a, a % 2 = 1 → lo < a → a ≤ hi → a ≠ a0 → 3 * a ∈ l ∧ a ∈ l ∧ 2 * a ∈ l)
    {x : ℕ} (h : T1P' lo hi a0 x) : x ∈ l := by
  obtain ⟨a, h1, h2, h3, h4, hx⟩ := t1'_cases h
  obtain ⟨m3, m1, m2⟩ := hl a h1 h2 h3 h4
  rcases hx with rfl | rfl | rfl <;> assumption

theorem t1'_surj {as : List ℕ} {lo hi a0 : ℕ}
    (has : ∀ a, a % 2 = 1 → lo < a → a ≤ hi → a ≠ a0 → a ∈ as)
    {x : ℕ} (h : T1P' lo hi a0 x) : x ∈ t1Exps as := by
  obtain ⟨a, h1, h2, h3, h4, hx⟩ := t1'_cases h
  exact mem_t1Exps.mpr ⟨a, has a h1 h2 h3 h4, hx⟩

theorem t1'_iff {as : List ℕ} {lo hi a0 : ℕ}
    (has : ∀ a, a ∈ as ↔ a % 2 = 1 ∧ lo < a ∧ a ≤ hi ∧ a ≠ a0)
    {x : ℕ} : x ∈ t1Exps as ↔ T1P' lo hi a0 x := by
  constructor
  · rw [mem_t1Exps]
    rintro ⟨a, ha, hx⟩
    obtain ⟨h1, h2, h3, h4⟩ := (has a).mp ha
    exact t1P'_of h1 h2 h3 h4 hx
  · exact t1'_surj (fun a h1 h2 h3 h4 => (has a).mpr ⟨h1, h2, h3, h4⟩)

/-- Default index list with one index removed. -/
theorem mem_oddsIoc_erase {lo hi a0 a : ℕ} :
    a ∈ (oddsIoc lo hi).filter (fun a => a != a0) ↔ a % 2 = 1 ∧ lo < a ∧ a ≤ hi ∧ a ≠ a0 := by
  simp only [List.mem_filter, mem_oddsIoc, bne_iff_ne]
  tauto

theorem t1'_oddsIoc_iff {lo hi a0 x : ℕ} :
    x ∈ t1Exps ((oddsIoc lo hi).filter (fun a => a != a0)) ↔ T1P' lo hi a0 x :=
  t1'_iff (fun _ => mem_oddsIoc_erase)

theorem t1'_expP {n lo hi a0 x : ℕ} (hlo : n < 2 * lo + 2) (hhi : 3 * hi ≤ 2 * n)
    (h : T1P' lo hi a0 x) : ExpP n x := by
  unfold T1P' at h
  unfold ExpP
  omega

/-! ## 2. T2: triples `{2s + D | s, s + D}`, `s` odd in `(lo, hi]`, `D = 2h` with `h` even

In `uniform.py`: `S2 = s_0 < s_1 < …` are the consecutive odd numbers of `(N/3, N/2]`, the
triple of index `i` is `{s_i + s_{i+h} | s_i, s_{i+h}}` and `s_{i+h} = s_i + 2h`. -/

/-- The exponents consumed by T2: the odd numbers of `(lo, hi]` and of `(lo + D, hi + D]`, and
the numbers `≡ 2 (mod 4)` of `(2lo + D, 2hi + D]`. -/
def T2P (lo hi D x : ℕ) : Prop :=
  (x % 2 = 1 ∧ lo < x ∧ x ≤ hi) ∨ (x % 2 = 1 ∧ lo + D < x ∧ x ≤ hi + D) ∨
    (x % 4 = 2 ∧ 2 * lo + D < x ∧ x ≤ 2 * hi + D)

/-- **T2, surjective direction (arithmetic core).** -/
theorem t2_cases {lo hi D x : ℕ} (hD : D % 4 = 0) (h : T2P lo hi D x) :
    ∃ s, s % 2 = 1 ∧ lo < s ∧ s ≤ hi ∧ (x = 2 * s + D ∨ x = s ∨ x = s + D) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨x, h1, h2, h3, Or.inr (Or.inl rfl)⟩
  · exact ⟨x - D, by omega, by omega, by omega, by omega⟩
  · exact ⟨(x - D) / 2, by omega, by omega, by omega, by omega⟩

/-- Converse of `t2_cases`. -/
theorem t2P_of {lo hi D s x : ℕ} (hD : D % 4 = 0) (h1 : s % 2 = 1) (h2 : lo < s) (h3 : s ≤ hi)
    (hx : x = 2 * s + D ∨ x = s ∨ x = s + D) : T2P lo hi D x := by
  unfold T2P
  omega

theorem t2_surj_of {l : List ℕ} {lo hi D : ℕ} (hD : D % 4 = 0)
    (hl : ∀ s, s % 2 = 1 → lo < s → s ≤ hi → 2 * s + D ∈ l ∧ s ∈ l ∧ s + D ∈ l)
    {x : ℕ} (h : T2P lo hi D x) : x ∈ l := by
  obtain ⟨s, h1, h2, h3, hx⟩ := t2_cases hD h
  obtain ⟨m3, m1, m2⟩ := hl s h1 h2 h3
  rcases hx with rfl | rfl | rfl <;> assumption

/-- The exponents of the T2 triples over an index list, group by group (the sum first). -/
def t2Exps (ss : List ℕ) (D : ℕ) : List ℕ := ss.flatMap (fun s => [2 * s + D, s, s + D])

theorem mem_t2Exps {ss : List ℕ} {D x : ℕ} :
    x ∈ t2Exps ss D ↔ ∃ s ∈ ss, x = 2 * s + D ∨ x = s ∨ x = s + D := by
  simp [t2Exps]

theorem length_t2Exps (ss : List ℕ) (D : ℕ) : (t2Exps ss D).length = 3 * ss.length := by
  simp [t2Exps, List.length_flatMap]
  omega

theorem t2_surj {ss : List ℕ} {lo hi D : ℕ} (hD : D % 4 = 0)
    (hss : ∀ s, s % 2 = 1 → lo < s → s ≤ hi → s ∈ ss) {x : ℕ} (h : T2P lo hi D x) :
    x ∈ t2Exps ss D := by
  obtain ⟨s, h1, h2, h3, hx⟩ := t2_cases hD h
  exact mem_t2Exps.mpr ⟨s, hss s h1 h2 h3, hx⟩

theorem t2_iff {ss : List ℕ} {lo hi D : ℕ} (hD : D % 4 = 0)
    (hss : ∀ s, s ∈ ss ↔ s % 2 = 1 ∧ lo < s ∧ s ≤ hi) {x : ℕ} :
    x ∈ t2Exps ss D ↔ T2P lo hi D x := by
  constructor
  · rw [mem_t2Exps]
    rintro ⟨s, hs, hx⟩
    obtain ⟨h1, h2, h3⟩ := (hss s).mp hs
    exact t2P_of hD h1 h2 h3 hx
  · exact t2_surj hD (fun s h1 h2 h3 => (hss s).mpr ⟨h1, h2, h3⟩)

theorem t2_oddsIoc_iff {lo hi D x : ℕ} (hD : D % 4 = 0) :
    x ∈ t2Exps (oddsIoc lo hi) D ↔ T2P lo hi D x :=
  t2_iff hD (fun _ => mem_oddsIoc)

/-- **T2 exponents are exponents**: `n < 2lo + 2` (so `s > N/4`) and `2hi + D ≤ 2n` (the largest
sum is at most `N`). -/
theorem t2_expP {n lo hi D x : ℕ} (hD : D % 4 = 0) (hlo : n < 2 * lo + 2)
    (hhi : 2 * hi + D ≤ 2 * n) (h : T2P lo hi D x) : ExpP n x := by
  unfold T2P at h
  unfold ExpP
  omega

/-- Index form of T2: `s_i = s0 + 2i`, `i < t`, shift `h` (so `D = 2h`). The predicate is
`T2P (s0 - 1) (s0 + 2t - 2) (2h)`; this lemma states it without subtraction. -/
theorem t2_cases_idx {s0 t h x : ℕ} (hs0 : s0 % 2 = 1) (hh : h % 2 = 0)
    (hx : (x % 2 = 1 ∧ s0 ≤ x ∧ x < s0 + 2 * t) ∨ (x % 2 = 1 ∧ s0 + 2 * h ≤ x ∧ x < s0 + 2 * h + 2 * t) ∨
      (x % 4 = 2 ∧ 2 * s0 + 2 * h ≤ x ∧ x < 2 * s0 + 2 * h + 4 * t)) :
    ∃ i, i < t ∧ (x = 2 * (s0 + 2 * i) + 2 * h ∨ x = s0 + 2 * i ∨ x = s0 + 2 * i + 2 * h) := by
  rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨(x - s0) / 2, by omega, by omega⟩
  · exact ⟨(x - s0 - 2 * h) / 2, by omega, by omega⟩
  · exact ⟨(x - 2 * s0 - 2 * h) / 4, by omega, by omega⟩

/-! ## 3. F: fives `{y, y+4 | x, x+2, v}` -/

/-- The exponents consumed by `J` fives in ascending form `y = y0 + 6i`, `x = x0 + 4i`,
`v = v0 + 4i` (`i < J`), when `y0 ≡ 1 (mod 6)`, `x0` is odd and `v0 ≡ 2 (mod 4)`:
the odd non-multiples of 3 in `[y0, y0 + 6J)`, the odd numbers of `[x0, x0 + 4J)`, and the
numbers `≡ 2 (mod 4)` of `[v0, v0 + 4J)`. -/
def FP (y0 x0 v0 J x : ℕ) : Prop :=
  (x % 2 = 1 ∧ x % 3 ≠ 0 ∧ y0 ≤ x ∧ x < y0 + 6 * J) ∨ (x % 2 = 1 ∧ x0 ≤ x ∧ x < x0 + 4 * J) ∨
    (x % 4 = 2 ∧ v0 ≤ x ∧ x < v0 + 4 * J)

/-- **F, surjective direction (arithmetic core).** -/
theorem f_cases {y0 x0 v0 J x : ℕ} (hy : y0 % 6 = 1) (hx0 : x0 % 2 = 1) (hv : v0 % 4 = 2)
    (h : FP y0 x0 v0 J x) :
    ∃ i, i < J ∧ (x = y0 + 6 * i ∨ x = y0 + 6 * i + 4 ∨ x = x0 + 4 * i ∨ x = x0 + 4 * i + 2 ∨
      x = v0 + 4 * i) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨(x - y0) / 6, by omega, by omega⟩
  · exact ⟨(x - x0) / 4, by omega, by omega⟩
  · exact ⟨(x - v0) / 4, by omega, by omega⟩

/-- Converse of `f_cases`. -/
theorem fP_of {y0 x0 v0 J i x : ℕ} (hy : y0 % 6 = 1) (hx0 : x0 % 2 = 1) (hv : v0 % 4 = 2)
    (hi : i < J)
    (hx : x = y0 + 6 * i ∨ x = y0 + 6 * i + 4 ∨ x = x0 + 4 * i ∨ x = x0 + 4 * i + 2 ∨
      x = v0 + 4 * i) : FP y0 x0 v0 J x := by
  unfold FP
  omega

theorem f_surj_of {l : List ℕ} {y0 x0 v0 J : ℕ} (hy : y0 % 6 = 1) (hx0 : x0 % 2 = 1)
    (hv : v0 % 4 = 2)
    (hl : ∀ i, i < J → y0 + 6 * i ∈ l ∧ y0 + 6 * i + 4 ∈ l ∧ x0 + 4 * i ∈ l ∧
      x0 + 4 * i + 2 ∈ l ∧ v0 + 4 * i ∈ l)
    {x : ℕ} (h : FP y0 x0 v0 J x) : x ∈ l := by
  obtain ⟨i, hi, hx⟩ := f_cases hy hx0 hv h
  obtain ⟨m1, m2, m3, m4, m5⟩ := hl i hi
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The exponents of the fives, group by group, ascending form. -/
def fExps (y0 x0 v0 J : ℕ) : List ℕ :=
  (List.range J).flatMap (fun i => [y0 + 6 * i, y0 + 6 * i + 4, x0 + 4 * i, x0 + 4 * i + 2,
    v0 + 4 * i])

theorem mem_fExps {y0 x0 v0 J x : ℕ} :
    x ∈ fExps y0 x0 v0 J ↔ ∃ i, i < J ∧ (x = y0 + 6 * i ∨ x = y0 + 6 * i + 4 ∨ x = x0 + 4 * i ∨
      x = x0 + 4 * i + 2 ∨ x = v0 + 4 * i) := by
  simp [fExps]

theorem length_fExps (y0 x0 v0 J : ℕ) : (fExps y0 x0 v0 J).length = 5 * J := by
  simp [fExps, List.length_flatMap]
  omega

theorem f_iff {y0 x0 v0 J x : ℕ} (hy : y0 % 6 = 1) (hx0 : x0 % 2 = 1) (hv : v0 % 4 = 2) :
    x ∈ fExps y0 x0 v0 J ↔ FP y0 x0 v0 J x := by
  rw [mem_fExps]
  exact ⟨fun ⟨i, hi, hx⟩ => fP_of hy hx0 hv hi hx, f_cases hy hx0 hv⟩

/-- The group identity of a five: `y + (y + 4) = x + (x + 2) + v` when `v + 2x = 2y + 2`.
The relation is preserved along the family (`6 + 6 = 4 + 4 + 4`). -/
theorem f_sum {y0 x0 v0 i : ℕ} (hrel : v0 + 2 * x0 = 2 * y0 + 2) :
    (y0 + 6 * i) + (y0 + 6 * i + 4) = (x0 + 4 * i) + (x0 + 4 * i + 2) + (v0 + 4 * i) := by
  omega

/-- **F exponents are exponents**: `x`-run above `N/4` (E1: above `N/2`), `v`-run above `N/2`,
all three runs below `N` (largest elements `y0 + 6J − 2`, `x0 + 4J − 2`, `v0 + 4J − 4`). -/
theorem f_expP {n y0 x0 v0 J x : ℕ} (hy1 : y0 % 2 = 1) (hx1 : x0 % 2 = 1) (hv2 : v0 % 4 = 2)
    (hy : n < 2 * y0) (hx0 : n < 2 * x0) (hv : n < v0)
    (hyN : y0 + 6 * J ≤ 2 * n + 2) (hxN : x0 + 4 * J ≤ 2 * n + 2) (hvN : v0 + 4 * J ≤ 2 * n + 4)
    (h : FP y0 x0 v0 J x) : ExpP n x := by
  unfold FP at h
  unfold ExpP
  omega

/-- Descending form of `uniform.py`: `y = Y − 6i`, `x = X − 4i`, `v = V − 4i` (`i < J`), with
`Y ≡ 1 (mod 6)`, `X` odd, `V ≡ 2 (mod 4)`. The subtractions are truncated; they are exact when
`6(J−1) ≤ Y`, `4(J−1) ≤ X`, `4(J−1) ≤ V`; `fdesc_cases` needs only the bound for `X`
(without it `x = 1` is a counterexample). -/
def FPdesc (Y X V J x : ℕ) : Prop :=
  (x % 2 = 1 ∧ x % 3 ≠ 0 ∧ Y + 6 ≤ x + 6 * J ∧ x ≤ Y + 4) ∨
    (x % 2 = 1 ∧ X + 4 ≤ x + 4 * J ∧ x ≤ X + 2) ∨ (x % 4 = 2 ∧ V + 4 ≤ x + 4 * J ∧ x ≤ V)

theorem fdesc_cases {Y X V J x : ℕ} (hY : Y % 6 = 1) (hX : X % 2 = 1) (hV : V % 4 = 2)
    (hXJ : 4 * J ≤ X + 4) (h : FPdesc Y X V J x) :
    ∃ i, i < J ∧ (x = Y - 6 * i ∨ x = Y - 6 * i + 4 ∨ x = X - 4 * i ∨ x = X - 4 * i + 2 ∨
      x = V - 4 * i) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨(Y + 4 - x) / 6, by omega, by omega⟩
  · exact ⟨(X + 2 - x) / 4, by omega, by omega⟩
  · exact ⟨(V - x) / 4, by omega, by omega⟩

theorem fdesc_surj_of {l : List ℕ} {Y X V J : ℕ} (hY : Y % 6 = 1) (hX : X % 2 = 1)
    (hV : V % 4 = 2) (hXJ : 4 * J ≤ X + 4)
    (hl : ∀ i, i < J → Y - 6 * i ∈ l ∧ Y - 6 * i + 4 ∈ l ∧ X - 4 * i ∈ l ∧
      X - 4 * i + 2 ∈ l ∧ V - 4 * i ∈ l)
    {x : ℕ} (h : FPdesc Y X V J x) : x ∈ l := by
  obtain ⟨i, hi, hx⟩ := fdesc_cases hY hX hV hXJ h
  obtain ⟨m1, m2, m3, m4, m5⟩ := hl i hi
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The descending predicate is the ascending one with `y0 = Y − 6(J−1)` etc. -/
theorem fPdesc_iff {Y X V J x : ℕ} (hY : Y % 6 = 1) (hX : X % 2 = 1) (hV : V % 4 = 2)
    (hYJ : 6 * J ≤ Y + 6) (hXJ : 4 * J ≤ X + 4) (hVJ : 4 * J ≤ V + 4) :
    FPdesc Y X V J x ↔ FP (Y + 6 - 6 * J) (X + 4 - 4 * J) (V + 4 - 4 * J) J x := by
  unfold FPdesc FP
  omega

/-! ## 4. Runs, dominoes and quads

After T1, T2 and F the remaining exponents form a bounded number of *runs*: consecutive odd
numbers, consecutive numbers `≡ 2 (mod 4)` ("V"), or consecutive odd non-multiples of 3
("rough"). `uniform.py` cuts every run into dominoes `(x, x + d)` and pairs dominoes into quads
`{p, q + d | p + d, q}`. For the cover only the set of exponents matters, so the pieces are the
runs; the lemmas below produce the index of the domino or of the quad block. -/

/-- A general arithmetic progression `a, a + d, …, a + d(c − 1)`. -/
def RunP (a d c x : ℕ) : Prop := a ≤ x ∧ x < a + d * c ∧ x % d = a % d

theorem run_cases {a d c x : ℕ} (h : RunP a d c x) : ∃ i, i < c ∧ x = a + d * i := by
  obtain ⟨h1, h2, h3⟩ := h
  have hdvd : d ∣ x - a := (Nat.modEq_iff_dvd' h1).mp h3.symm
  obtain ⟨i, hi⟩ := hdvd
  refine ⟨i, ?_, by omega⟩
  have h4 : d * i < d * c := by omega
  exact Nat.lt_of_mul_lt_mul_left h4

theorem runP_of {a d c i : ℕ} (hd : 0 < d) (hi : i < c) : RunP a d c (a + d * i) := by
  refine ⟨Nat.le_add_right _ _, ?_, Nat.add_mul_mod_self_left a d i⟩
  have h : d * i < d * c := (Nat.mul_lt_mul_left hd).mpr hi
  omega

/-- `m` consecutive odd numbers from the odd `x0`. -/
def OddRunP (x0 m x : ℕ) : Prop := x % 2 = 1 ∧ x0 ≤ x ∧ x < x0 + 2 * m

/-- `m` consecutive numbers `≡ 2 (mod 4)` from `v0 ≡ 2 (mod 4)`. -/
def VRunP (v0 m x : ℕ) : Prop := x % 4 = 2 ∧ v0 ≤ x ∧ x < v0 + 4 * m

/-- The odd non-multiples of 3 in `[y0, y0 + 6c)` (`2c` numbers when `y0 ≡ ±1 mod 6`). -/
def RoughRunP (y0 c x : ℕ) : Prop := x % 2 = 1 ∧ x % 3 ≠ 0 ∧ y0 ≤ x ∧ x < y0 + 6 * c

theorem oddRun_cases {x0 m x : ℕ} (h0 : x0 % 2 = 1) (h : OddRunP x0 m x) :
    ∃ i, i < m ∧ x = x0 + 2 * i := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨(x - x0) / 2, by omega, by omega⟩

theorem vRun_cases {v0 m x : ℕ} (h0 : v0 % 4 = 2) (h : VRunP v0 m x) :
    ∃ i, i < m ∧ x = v0 + 4 * i := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨(x - v0) / 4, by omega, by omega⟩

/-- Dominoes `(x, x + 2)` of an odd run: `x = x0 + 4i`, `i < c` (the run has `2c` terms). -/
theorem oddRun_dominoes {x0 c x : ℕ} (h0 : x0 % 2 = 1) (h : OddRunP x0 (2 * c) x) :
    ∃ i, i < c ∧ (x = x0 + 4 * i ∨ x = x0 + 4 * i + 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨(x - x0) / 4, by omega, by omega⟩

/-- Dominoes `(v, v + 4)` of a V run: `v = v0 + 8i`, `i < c`. -/
theorem vRun_dominoes {v0 c x : ℕ} (h0 : v0 % 4 = 2) (h : VRunP v0 (2 * c) x) :
    ∃ i, i < c ∧ (x = v0 + 8 * i ∨ x = v0 + 8 * i + 4) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨(x - v0) / 8, by omega, by omega⟩

/-- Dominoes `(y, y + 4)` of a rough run starting at `y0 ≡ 1 (mod 6)`: `y = y0 + 6i`. -/
theorem roughRun_dominoes4 {y0 c x : ℕ} (h0 : y0 % 6 = 1) (h : RoughRunP y0 c x) :
    ∃ i, i < c ∧ (x = y0 + 6 * i ∨ x = y0 + 6 * i + 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h6 : x % 6 = 1 ∨ x % 6 = 5 := by omega
  exact ⟨(x - y0) / 6, by omega, by omega⟩

/-- Dominoes `(y, y + 2)` of a rough run starting at `y0 ≡ 5 (mod 6)`: `y = y0 + 6i`. -/
theorem roughRun_dominoes2 {y0 c x : ℕ} (h0 : y0 % 6 = 5) (h : RoughRunP y0 c x) :
    ∃ i, i < c ∧ (x = y0 + 6 * i ∨ x = y0 + 6 * i + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h6 : x % 6 = 1 ∨ x % 6 = 5 := by omega
  exact ⟨(x - y0) / 6, by omega, by omega⟩

/-- Exponents of the dominoes `(a + P·i, a + P·i + d)`, `i < c`, pair by pair. -/
def dominoExps (a P d c : ℕ) : List ℕ := (List.range c).flatMap (fun i => [a + P * i, a + P * i + d])

theorem mem_dominoExps {a P d c x : ℕ} :
    x ∈ dominoExps a P d c ↔ ∃ i, i < c ∧ (x = a + P * i ∨ x = a + P * i + d) := by
  simp [dominoExps]

theorem length_dominoExps (a P d c : ℕ) : (dominoExps a P d c).length = 2 * c := by
  simp [dominoExps, List.length_flatMap]
  omega

theorem oddRun_iff_dominoExps {x0 c x : ℕ} (h0 : x0 % 2 = 1) :
    x ∈ dominoExps x0 4 2 c ↔ OddRunP x0 (2 * c) x := by
  rw [mem_dominoExps]
  refine ⟨?_, oddRun_dominoes h0⟩
  rintro ⟨i, hi, hx⟩
  unfold OddRunP
  omega

theorem vRun_iff_dominoExps {v0 c x : ℕ} (h0 : v0 % 4 = 2) :
    x ∈ dominoExps v0 8 4 c ↔ VRunP v0 (2 * c) x := by
  rw [mem_dominoExps]
  refine ⟨?_, vRun_dominoes h0⟩
  rintro ⟨i, hi, hx⟩
  unfold VRunP
  omega

theorem roughRun_iff_dominoExps4 {y0 c x : ℕ} (h0 : y0 % 6 = 1) :
    x ∈ dominoExps y0 6 4 c ↔ RoughRunP y0 c x := by
  rw [mem_dominoExps]
  refine ⟨?_, roughRun_dominoes4 h0⟩
  rintro ⟨i, hi, hx⟩
  unfold RoughRunP
  omega

theorem roughRun_iff_dominoExps2 {y0 c x : ℕ} (h0 : y0 % 6 = 5) :
    x ∈ dominoExps y0 6 2 c ↔ RoughRunP y0 c x := by
  rw [mem_dominoExps]
  refine ⟨?_, roughRun_dominoes2 h0⟩
  rintro ⟨i, hi, hx⟩
  unfold RoughRunP
  omega

/-- Quads of `uniform.py`: in a block of four consecutive dominoes `δ_0, δ_1, δ_2, δ_3` of a run
(`δ_t = (p + P·t, p + P·t + d)`) the quads are `{δ_0, δ_2}` and `{δ_1, δ_3}`, each written
`[p, q + d, p + d, q]` (`{p, q + d | p + d, q}`). Block `b` starts at `a + 4P·b`. -/
def quadExps (a P d B : ℕ) : List ℕ :=
  (List.range B).flatMap (fun b =>
    [a + P * (4 * b), a + P * (4 * b + 2) + d, a + P * (4 * b) + d, a + P * (4 * b + 2),
     a + P * (4 * b + 1), a + P * (4 * b + 3) + d, a + P * (4 * b + 1) + d, a + P * (4 * b + 3)])

theorem length_quadExps (a P d B : ℕ) : (quadExps a P d B).length = 8 * B := by
  simp [quadExps, List.length_flatMap]
  omega

/-- The quads of `B` blocks use exactly the exponents of the `4B` dominoes. -/
theorem mem_quadExps {a P d B x : ℕ} : x ∈ quadExps a P d B ↔ x ∈ dominoExps a P d (4 * B) := by
  simp only [quadExps, dominoExps, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨b, hb, hx⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4 * b, by omega, Or.inl rfl⟩
    · exact ⟨4 * b + 2, by omega, Or.inr rfl⟩
    · exact ⟨4 * b, by omega, Or.inr rfl⟩
    · exact ⟨4 * b + 2, by omega, Or.inl rfl⟩
    · exact ⟨4 * b + 1, by omega, Or.inl rfl⟩
    · exact ⟨4 * b + 3, by omega, Or.inr rfl⟩
    · exact ⟨4 * b + 1, by omega, Or.inr rfl⟩
    · exact ⟨4 * b + 3, by omega, Or.inl rfl⟩
  · rintro ⟨i, hi, hx⟩
    refine ⟨i / 4, by omega, ?_⟩
    have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · have e : 4 * (i / 4) = i := by omega
      rw [e]; tauto
    · have e : 4 * (i / 4) + 1 = i := by omega
      rw [e]; tauto
    · have e : 4 * (i / 4) + 2 = i := by omega
      rw [e]; tauto
    · have e : 4 * (i / 4) + 3 = i := by omega
      rw [e]; tauto

/-- Odd run of `8B` terms = quads of D2 dominoes. -/
theorem oddRun_iff_quadExps {x0 B x : ℕ} (h0 : x0 % 2 = 1) :
    x ∈ quadExps x0 4 2 B ↔ OddRunP x0 (8 * B) x := by
  rw [mem_quadExps, oddRun_iff_dominoExps h0]
  unfold OddRunP
  omega

/-- V run of `8B` terms = quads of D4 dominoes. -/
theorem vRun_iff_quadExps {v0 B x : ℕ} (h0 : v0 % 4 = 2) :
    x ∈ quadExps v0 8 4 B ↔ VRunP v0 (8 * B) x := by
  rw [mem_quadExps, vRun_iff_dominoExps h0]
  unfold VRunP
  omega

/-- Rough run from `y0 ≡ 1 (mod 6)` = quads of `(y, y + 4)` dominoes. -/
theorem roughRun_iff_quadExps4 {y0 B x : ℕ} (h0 : y0 % 6 = 1) :
    x ∈ quadExps y0 6 4 B ↔ RoughRunP y0 (4 * B) x := by
  rw [mem_quadExps, roughRun_iff_dominoExps4 h0]

/-- Rough run from `y0 ≡ 5 (mod 6)` = quads of `(y, y + 2)` dominoes. -/
theorem roughRun_iff_quadExps2 {y0 B x : ℕ} (h0 : y0 % 6 = 5) :
    x ∈ quadExps y0 6 2 B ↔ RoughRunP y0 (4 * B) x := by
  rw [mem_quadExps, roughRun_iff_dominoExps2 h0]

/-- The quad identity `p + (q + d) = (p + d) + q`. -/
theorem quad_sum (p q d : ℕ) : p + (q + d) = (p + d) + q := by omega

/-- Runs are exponents (the last element of the run is at most `N = 2n`). -/
theorem oddRun_expP {n x0 m x : ℕ} (h0 : x0 % 2 = 1) (hlo : n < 2 * x0)
    (hhi : x0 + 2 * m ≤ 2 * n + 2)
    (h : OddRunP x0 m x) : ExpP n x := by
  unfold OddRunP at h
  unfold ExpP
  omega

theorem vRun_expP {n v0 m x : ℕ} (h0 : v0 % 4 = 2) (hlo : n < v0)
    (hhi : v0 + 4 * m ≤ 2 * n + 4)
    (h : VRunP v0 m x) : ExpP n x := by
  unfold VRunP at h
  unfold ExpP
  omega

theorem roughRun_expP {n y0 c x : ℕ} (h0 : y0 % 2 = 1) (hlo : n < 2 * y0)
    (hhi : y0 + 6 * c ≤ 2 * n + 2)
    (h : RoughRunP y0 c x) : ExpP n x := by
  unfold RoughRunP at h
  unfold ExpP
  omega

/-- `F` in terms of runs: the `y`-part is a rough run, the `x`-part an odd run, the `v`-part a V
run. -/
theorem fP_iff_runs {y0 x0 v0 J x : ℕ} :
    FP y0 x0 v0 J x ↔ RoughRunP y0 J x ∨ OddRunP x0 (2 * J) x ∨ VRunP v0 J x := by
  unfold FP RoughRunP OddRunP VRunP
  omega

end PowerProducts.BinaryPieces

section Axioms
open PowerProducts.BinaryPieces
#print axioms t1_cases
#print axioms t1_surj_of
#print axioms t1_iff
#print axioms t1_expP
#print axioms t1'_cases
#print axioms t1'_iff
#print axioms t1P_iff_t1P'
#print axioms t2_cases
#print axioms t2_iff
#print axioms t2_expP
#print axioms t2_cases_idx
#print axioms f_cases
#print axioms f_iff
#print axioms f_expP
#print axioms fdesc_cases
#print axioms fPdesc_iff
#print axioms run_cases
#print axioms mem_quadExps
#print axioms oddRun_iff_quadExps
#print axioms vRun_iff_quadExps
#print axioms roughRun_iff_quadExps4
#print axioms roughRun_iff_quadExps2
#print axioms fP_iff_runs
end Axioms
