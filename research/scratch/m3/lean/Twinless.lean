import Mathlib
import PowerProducts.Signs

/-!
# Counting twinless squares (scratch, `research/scratch/m3/REPORT.md` §4)

* `window_count_le` / `sum_range_le_sum_of_windows` — (1) the `i`-th smallest offset is at least
  `m + 210 * (i / d)` when every window of 210 consecutive integers holds at most `d` admissible
  offsets.
* `hull_packing` — (2) ordered disjoint hulls inside `[lo, hi]`.
* `twinless_sum_bound`, `twinless_count_bound`, `twinless_count_lt` — (3) the combination.
* `two_mul_sqrt_le` — (4) `2 c √x ≤ x + c²`.
* `complete_append_of_suffix`, `complete_append_of_le`, `exists_signs_append_of_le` — (5)
  extending a complete list.
-/

namespace PowerProducts

/-! ## (1) Sum bound -/

/-- An interval of `j` windows of length 210 holds at most `d * j` admissible values. -/
theorem window_count_le (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hw : ∀ t, ((Finset.Ico t (t + 210)).filter P).card ≤ d) :
    ∀ (j t : ℕ), ((Finset.Ico t (t + 210 * j)).filter P).card ≤ d * j
  | 0, t => by simp
  | j + 1, t => by
    have hsplit : Finset.Ico t (t + 210 * (j + 1)) =
        Finset.Ico t (t + 210 * j) ∪ Finset.Ico (t + 210 * j) (t + 210 * j + 210) := by
      rw [show t + 210 * (j + 1) = t + 210 * j + 210 by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hsplit, Finset.filter_union]
    calc _ ≤ ((Finset.Ico t (t + 210 * j)).filter P).card +
          ((Finset.Ico (t + 210 * j) (t + 210 * j + 210)).filter P).card :=
            Finset.card_union_le _ _
      _ ≤ d * j + d := Nat.add_le_add (window_count_le P d hw j t) (hw _)
      _ = d * (j + 1) := by ring

/-- **(1) Sum bound.** The `i`-th smallest element of `S` is at least `m + 210 * (i / d)`. -/
theorem sum_range_le_sum_of_windows (P : ℕ → Prop) [DecidablePred P] (d m : ℕ)
    (hw : ∀ t, ((Finset.Ico t (t + 210)).filter P).card ≤ d) (S : Finset ℕ)
    (hS : ∀ q ∈ S, P q ∧ m ≤ q) :
    ∑ i ∈ Finset.range S.card, (m + 210 * (i / d)) ≤ ∑ q ∈ S, q := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem has, Finset.sum_range_succ, Finset.sum_insert has]
    have h1 := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have h2 : m + 210 * (s.card / d) ≤ a := by
      by_contra hcon
      push Not at hcon
      have hsub : insert a s ⊆ (Finset.Ico m (m + 210 * (s.card / d))).filter P := by
        intro x hx
        have hPx := hS x hx
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨hPx.2, ?_⟩, hPx.1⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hcon
        · exact lt_trans (hlt x hx) hcon
      have hc := (Finset.card_le_card hsub).trans (window_count_le P d hw _ m)
      rw [Finset.card_insert_of_notMem has] at hc
      have := Nat.mul_div_le s.card d
      omega
    omega

/-! ## (2) Hull packing -/

/-- **(2) Hull packing.** Ordered disjoint hulls `[a, a + q + g]` inside `[lo, hi]` have total
length at most `hi + 1 - lo`. (The hypothesis `lo ≤ hi + 1` only matters for `T = []`.) -/
theorem hull_packing (g hi : ℕ) :
    ∀ (T : List (ℕ × ℕ)) (lo : ℕ), lo ≤ hi + 1 →
      T.Pairwise (fun s t => s.1 + s.2 + g < t.1) →
      (∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi) →
      lo + (T.map (fun s => s.2 + g + 1)).sum ≤ hi + 1
  | [], lo, hlo, _, _ => by simpa using hlo
  | s :: T, lo, _, hp, hin => by
    rw [List.pairwise_cons] at hp
    have hs := hin s (by simp)
    have ih := hull_packing g hi T (s.1 + s.2 + g + 1) (by omega) hp.2
      (fun t ht => ⟨hp.1 t ht, (hin t (by simp [ht])).2⟩)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Nonempty form of (2), without the side condition `lo ≤ hi + 1`. -/
theorem hull_packing_of_ne_nil (g lo hi : ℕ) (T : List (ℕ × ℕ)) (hT : T ≠ [])
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi) :
    lo + (T.map (fun s => s.2 + g + 1)).sum ≤ hi + 1 := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil T hT
  have := hin s hs
  exact hull_packing g hi T lo (by omega) hp hin

/-! ## (3) Count bound -/

/-- **(3) Count bound, sum form.** -/
theorem twinless_sum_bound (P : ℕ → Prop) [DecidablePred P] (d g lo hi : ℕ)
    (hw : ∀ t, ((Finset.Ico t (t + 210)).filter P).card ≤ d) (T : List (ℕ × ℕ))
    (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2) :
    lo + ∑ i ∈ Finset.range T.length, (2 * g + 2 + 210 * (i / d)) ≤ hi + 1 := by
  have hpack := hull_packing g hi T lo hlo hp hin
  set S := (T.map Prod.snd).toFinset with hSdef
  have hcard : S.card = T.length := by
    rw [hSdef, List.toFinset_card_of_nodup hnd, List.length_map]
  have hsumS : ∑ q ∈ S, q = (T.map Prod.snd).sum := by
    rw [hSdef, List.sum_toFinset _ hnd, List.map_id']
  have h1 := sum_range_le_sum_of_windows P d (g + 1) hw S (by
    intro q hqS
    rw [hSdef, List.mem_toFinset, List.mem_map] at hqS
    obtain ⟨s, hs, rfl⟩ := hqS
    exact hq s hs)
  rw [hcard, hsumS] at h1
  have hmap : (T.map (fun s => s.2 + g + 1)).sum = (T.map Prod.snd).sum + T.length * (g + 1) := by
    clear hpack hp hin hnd hq hcard hsumS h1
    induction T with
    | nil => simp
    | cons s T ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  have hsplit : ∑ i ∈ Finset.range T.length, (2 * g + 2 + 210 * (i / d)) =
      T.length * (g + 1) + ∑ i ∈ Finset.range T.length, (g + 1 + 210 * (i / d)) := by
    have he : ∀ i, 2 * g + 2 + 210 * (i / d) = (g + 1) + (g + 1 + 210 * (i / d)) :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
  omega

/-- `∑_{i < d (n+1)} 210 ⌊i/d⌋ = 105 d (n+1) n`. -/
theorem sum_range_div_mul (d : ℕ) (hd : 0 < d) :
    ∀ n, ∑ i ∈ Finset.range (d * (n + 1)), 210 * (i / d) = 105 * d * (n + 1) * n
  | 0 => by
    rw [zero_add, mul_one]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [Finset.mem_range] at hi
      rw [Nat.div_eq_of_lt hi, mul_zero])]
    ring
  | n + 1 => by
    rw [show d * (n + 1 + 1) = d * (n + 1) + d by ring, Finset.sum_range_add,
      sum_range_div_mul d hd n]
    rw [Finset.sum_congr rfl (g := fun _ => 210 * (n + 1)) (fun x hx => by
      rw [Finset.mem_range] at hx
      rw [show d * (n + 1) + x = x + d * (n + 1) by ring, Nat.add_mul_div_left _ _ hd,
        Nat.div_eq_of_lt hx, zero_add])]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

/-- **(3) Count bound, usable form.** If `d (j+1) ≤ k` then `lo + 105 d (j+1) j ≤ hi + 1`. -/
theorem twinless_count_bound (P : ℕ → Prop) [DecidablePred P] (d g lo hi : ℕ) (hd : 0 < d)
    (hw : ∀ t, ((Finset.Ico t (t + 210)).filter P).card ≤ d) (T : List (ℕ × ℕ))
    (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2)
    (j : ℕ) (hj : d * (j + 1) ≤ T.length) :
    lo + 105 * d * (j + 1) * j ≤ hi + 1 := by
  have h := twinless_sum_bound P d g lo hi hw T hlo hp hin hnd hq
  have h2 : ∑ i ∈ Finset.range (d * (j + 1)), 210 * (i / d) ≤
      ∑ i ∈ Finset.range T.length, (2 * g + 2 + 210 * (i / d)) :=
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)).trans
      (Finset.sum_le_sum (fun _ _ => Nat.le_add_left _ _))
  rw [sum_range_div_mul d hd j] at h2
  omega

/-- **(3) Count bound, contrapositive.** -/
theorem twinless_count_lt (P : ℕ → Prop) [DecidablePred P] (d g lo hi : ℕ) (hd : 0 < d)
    (hw : ∀ t, ((Finset.Ico t (t + 210)).filter P).card ≤ d) (T : List (ℕ × ℕ))
    (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, P s.2 ∧ g + 1 ≤ s.2)
    (j : ℕ) (hj : hi + 1 < lo + 105 * d * (j + 1) * j) :
    T.length < d * (j + 1) := by
  by_contra hcon
  have := twinless_count_bound P d g lo hi hd hw T hlo hp hin hnd hq j (by omega)
  omega

/-! ## (4) Integer square root linearisation -/

/-- **(4)** `2 c ⌊√x⌋ ≤ x + c²` (AM–GM; `0 < c` is not needed). -/
theorem two_mul_sqrt_le (x c : ℕ) : 2 * c * Nat.sqrt x ≤ x + c * c := by
  have h1 := Nat.sqrt_le' x
  have h2 := two_mul_le_add_sq c (Nat.sqrt x)
  nlinarith

/-! ## (5) Extending a complete list

`Complete` (`PowerProducts/Complete.lean`) lists the largest element first: `Complete (c :: l)`
is by definition `c ≤ l.sum + 1 ∧ Complete l`, so adding one element `x ≤ l.sum + 1` in front
is the definition itself (`complete_cons`). Order-free signs: `Complete.exists_signs`,
`exists_signs_perm` (`PowerProducts/Signs.lean`). -/

theorem complete_cons {x : ℕ} {l : List ℕ} (hl : Complete l) (hx : x ≤ l.sum + 1) :
    Complete (x :: l) := ⟨hx, hl⟩

/-- Prepending `D` (largest first) to a complete `B`: each element of `D` is at most the sum of
`B` and of the elements of `D` after it, plus one. -/
theorem complete_append_of_suffix {B : List ℕ} (hB : Complete B) :
    ∀ {D : List ℕ}, (∀ c rest, (c :: rest) <:+ D → c ≤ rest.sum + B.sum + 1) →
      Complete (D ++ B)
  | [], _ => by simpa using hB
  | c :: D, h => by
    refine (show Complete (c :: (D ++ B)) from ⟨?_, complete_append_of_suffix hB
      (fun c' r hs => h c' r (hs.trans (List.suffix_cons c D)))⟩)
    rw [List.sum_append]
    exact h c D (List.suffix_refl _)

/-- If every element of `D` is at most `B.sum + 1`, then `D ++ B` is complete, in any order
of `D`. -/
theorem complete_append_of_le {B D : List ℕ} (hB : Complete B) (hD : ∀ x ∈ D, x ≤ B.sum + 1) :
    Complete (D ++ B) :=
  complete_append_of_suffix hB (fun c rest hs => by
    have := hD c (hs.subset (by simp))
    omega)

/-- Order-free corollary: if `B` is complete and every element of `D` is at most `B.sum + 1`,
then every target of the right parity with `|t| ≤ (B ++ D).sum` is a signed sum of `B ++ D`. -/
theorem exists_signs_append_of_le {B D : List ℕ} (hB : Complete B)
    (hD : ∀ x ∈ D, x ≤ B.sum + 1) (t : ℤ) (ht : |t| ≤ ((B ++ D).sum : ℤ))
    (hpar : t ≡ ((B ++ D).sum : ℤ) [ZMOD 2]) :
    ∃ s : List Bool, s.length = (B ++ D).length ∧ sgnSum s (B ++ D) = t := by
  have hperm : (B ++ D).Perm (D ++ B) := List.perm_append_comm
  have hsum : (D ++ B).sum = (B ++ D).sum := hperm.sum_eq.symm
  exact exists_signs_perm hperm t ((complete_append_of_le hB hD).exists_signs t
    (by rwa [hsum]) (by rwa [hsum]))

end PowerProducts
