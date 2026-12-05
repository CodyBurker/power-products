import PowerProducts.Classes
import PowerProducts.RoughSeq
import PowerProducts.Psi

/-!
# Class decomposition of the non-base numbers (Lemma B (B2), §2 of `research/asymptotic_proof.md`)

The non-base numbers `{x ∈ [1, A] : A < cellMax x}` are the disjoint union, over the smooth
`s ≤ A`, of the class runs `{s · rho i : Φ(A / m_s) ≤ i < Φ(A / s)}` (`nonbase_perm`).
-/

namespace PowerProducts

/-- The smooth numbers in `[1, A]` (`rough x = 1`). -/
noncomputable def smoothList (A : ℕ) : List ℕ :=
  ((Finset.Icc 1 A).filter (fun x => rough x = 1)).sort (· ≤ ·)

/-- Class run bounds of the smooth number `s`. -/
noncomputable def classLo (A s : ℕ) : ℕ := roughCount (A / V4.val (tileOf (sv s)).t4)
noncomputable def classHi (A s : ℕ) : ℕ := roughCount (A / s)

/-- The class run of the smooth number `s`: `s · rho i` for `classLo ≤ i < classHi`. -/
noncomputable def classRun (A s : ℕ) : List ℕ :=
  (List.range' (classLo A s) (classHi A s - classLo A s)).map (fun i => s * rho i)

theorem smoothList_length (A : ℕ) : (smoothList A).length ≤ (Nat.log 2 A + 1) ^ 4 := by
  rw [smoothList, Finset.length_sort]
  exact card_smooth_le A

theorem mem_smoothList {A s : ℕ} : s ∈ smoothList A ↔ 0 < s ∧ s ≤ A ∧ rough s = 1 := by
  rw [smoothList, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc]
  omega

theorem smoothList_spec (A : ℕ) :
    (smoothList A).Nodup ∧ ∀ s ∈ smoothList A, 0 < s ∧ s ≤ A ∧ rough s = 1 :=
  ⟨Finset.sort_nodup _ _, fun _ hs => mem_smoothList.1 hs⟩

/-- A smooth number is the value of its smooth vector. -/
theorem val_sv_of_smooth {s : ℕ} (hs : 0 < s) (h1 : rough s = 1) : V4.val (sv s) = s := by
  have e := val_sv_mul_rough hs
  rw [h1, mul_one] at e
  exact e

/-- For smooth `s` and rough `k`: `sv (s k) = sv s` and `rough (s k) = k`. -/
theorem sv_rough_smooth_mul {s k : ℕ} (hs : 0 < s) (h1 : rough s = 1)
    (hk : Nat.Coprime k 210) : sv (s * k) = sv s ∧ rough (s * k) = k :=
  sv_rough_of_eq hk (by rw [val_sv_of_smooth hs h1])

theorem rho_strictMono : StrictMono rho := strictMono_nat_of_lt_succ rho_lt_succ

theorem rho_pos (i : ℕ) : 0 < rho i :=
  Nat.pos_of_ne_zero (by intro h; have := rho_coprime i; rw [h] at this; norm_num at this)

theorem mem_classRun {A s x : ℕ} :
    x ∈ classRun A s ↔ ∃ i, classLo A s ≤ i ∧ i < classHi A s ∧ x = s * rho i := by
  simp only [classRun, List.mem_map, List.mem_range']
  constructor
  · rintro ⟨i, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨classLo A s + j, by omega, by omega, by rw [one_mul]⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i, ⟨i - classLo A s, by omega, by rw [one_mul]; omega⟩, rfl⟩

theorem classRun_nodup {A s : ℕ} (hs : 0 < s) : (classRun A s).Nodup := by
  refine (List.nodup_range' ..).map ?_
  intro i j h
  exact rho_strictMono.injective (Nat.eq_of_mul_eq_mul_left hs h)

/-- Membership in the union of class runs. -/
theorem mem_flatMap_classRun {A x : ℕ} :
    x ∈ (smoothList A).flatMap (classRun A) ↔ 1 ≤ x ∧ x ≤ A ∧ A < cellMax x := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨hs0, -, hs1⟩ := mem_smoothList.1 hs
    obtain ⟨i, hlo, hhi, rfl⟩ := mem_classRun.1 hx
    obtain ⟨hsv, hr⟩ := sv_rough_smooth_mul hs0 hs1 (rho_coprime i)
    have hx0 : 0 < s * rho i := Nat.mul_pos hs0 (rho_pos i)
    have key := (nonbase_iff_index (A := A) hx0).2
    rw [hsv, hr, roughCount_rho, Nat.add_sub_cancel, val_sv_of_smooth hs0 hs1] at key
    exact ⟨hx0, key ⟨hlo, hhi⟩⟩
  · rintro ⟨hx1, hxA, hc⟩
    have hx0 : 0 < x := hx1
    have e := val_sv_mul_rough hx0
    have hk := rough_coprime hx0
    have hkpos := rough_pos hx0
    set s := V4.val (sv x) with hsdef
    have hs0 : 0 < s := V4.val_pos _
    obtain ⟨hss, hs1⟩ := sv_rough_of_eq (x := s) (v := sv x) (Nat.coprime_one_left 210)
      (by rw [mul_one])
    have hsA : s ≤ A := by
      have := Nat.le_mul_of_pos_right s hkpos
      rw [e] at this
      omega
    refine ⟨s, mem_smoothList.2 ⟨hs0, hsA, hs1⟩, ?_⟩
    have key := (nonbase_iff_index (A := A) hx0).1 ⟨hxA, hc⟩
    refine mem_classRun.2 ⟨roughCount (rough x) - 1, ?_, ?_, ?_⟩
    · rw [classLo, hss]; exact key.1
    · exact key.2
    · rw [rho_of_coprime hk, e]

theorem flatMap_classRun_nodup (A : ℕ) : ((smoothList A).flatMap (classRun A)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun s hs => classRun_nodup (mem_smoothList.1 hs).1, ?_⟩
  refine (smoothList_spec A).1.pairwise_of_forall_ne ?_
  intro s hs t ht hst
  obtain ⟨hs0, -, hs1⟩ := mem_smoothList.1 hs
  obtain ⟨ht0, -, ht1⟩ := mem_smoothList.1 ht
  rw [Function.onFun, List.disjoint_left]
  intro x hxs hxt
  obtain ⟨i, -, -, rfl⟩ := mem_classRun.1 hxs
  obtain ⟨j, -, -, hij⟩ := mem_classRun.1 hxt
  have h1 := (sv_rough_smooth_mul hs0 hs1 (rho_coprime i)).1
  have h2 := (sv_rough_smooth_mul ht0 ht1 (rho_coprime j)).1
  rw [hij] at h1
  apply hst
  rw [← val_sv_of_smooth hs0 hs1, ← val_sv_of_smooth ht0 ht1, ← h1, h2]

/-- **Class decomposition.** -/
theorem nonbase_perm (A : ℕ) :
    ((smoothList A).flatMap (classRun A)).Perm
      (((Finset.Icc 1 A).filter (fun x => A < cellMax x)).sort (· ≤ ·)) := by
  rw [List.perm_ext_iff_of_nodup (flatMap_classRun_nodup A) (Finset.sort_nodup _ _)]
  intro x
  rw [mem_flatMap_classRun, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc, and_assoc]

end PowerProducts
