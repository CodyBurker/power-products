import PowerProducts.M3Specs

/-!
# W0: the greedy X-sign lemma (`research/m4/structure/report.md` §2)

* `greedy_signs`: for vectors `w_i ∈ ℤ^k` and a set `c` of coordinates there are signs `e_i` with
  `‖Σ e_i w_i‖²_c ≤ Σ ‖w_i‖²_c` (squared norm on the coordinates in `c`); proof: choose
  `e_i ⟨S, w_i⟩_c ≤ 0` (one list induction).
* `coord_le_of_nsq`: then every coordinate in `c` is at most `m` in absolute value once
  `Σ ‖w_i‖²_c < (m + 1)²`.
* `target_bound_greedy`: the singles X of M3 (pairwise distinct non-AB types, any orientations,
  plus two star singles), each with a sign `±` of our choice, have targets
  `(310, 43, 43, 43)` (signs greedy in `(e2, d5, d7)`) or `(310, 221, 25, 25)` (greedy in
  `(d5, d7)`); `targetSpecG3`, `targetSpecG2` in the shape of `M3I.TargetSpec`.
* `signed_gadgets`: the sign is one the QG model allows (`mkQG … sw s s` negates the whole defect);
  generalises `plus_gadgets`.
* `basisCoord_signed_parity`: signs do not change the targets mod 2 (so `parity_fix` is unaffected).
-/

namespace PowerProducts
namespace W0

open M3I

/-! ## The generic lemma -/

/-- Squared norm on the coordinates in `c`. -/
def nsq {k : ℕ} (c : Finset (Fin k)) (v : Fin k → ℤ) : ℤ := ∑ j ∈ c, v j ^ 2

/-- Inner product on the coordinates in `c`. -/
def dotc {k : ℕ} (c : Finset (Fin k)) (v w : Fin k → ℤ) : ℤ := ∑ j ∈ c, v j * w j

/-- The signed sum `Σ sgnZ e_i • w_i`. -/
def sgnSumV {k : ℕ} (e : List Bool) (w : List (Fin k → ℤ)) : Fin k → ℤ :=
  (List.zipWith (fun s v => sgnZ s • v) e w).sum

theorem nsq_nonneg {k : ℕ} (c : Finset (Fin k)) (v : Fin k → ℤ) : 0 ≤ nsq c v :=
  Finset.sum_nonneg (fun j _ => sq_nonneg (v j))

theorem nsq_add {k : ℕ} (c : Finset (Fin k)) (S v : Fin k → ℤ) :
    nsq c (S + v) = nsq c S + 2 * dotc c S v + nsq c v := by
  simp only [nsq, dotc, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem nsq_sub {k : ℕ} (c : Finset (Fin k)) (S v : Fin k → ℤ) :
    nsq c (S + -v) = nsq c S - 2 * dotc c S v + nsq c v := by
  simp only [nsq, dotc, Pi.add_apply, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- **Greedy signs.** For every list of vectors there are signs with
`‖Σ e_i w_i‖²_c ≤ Σ ‖w_i‖²_c`. -/
theorem greedy_signs {k : ℕ} (c : Finset (Fin k)) :
    ∀ w : List (Fin k → ℤ), ∃ e : List Bool, e.length = w.length ∧
      nsq c (sgnSumV e w) ≤ (w.map (nsq c)).sum
  | [] => ⟨[], rfl, by simp [nsq, sgnSumV]⟩
  | v :: w => by
    obtain ⟨e, he, hS⟩ := greedy_signs c w
    by_cases h : dotc c (sgnSumV e w) v ≤ 0
    · refine ⟨true :: e, by simp [he], ?_⟩
      have : sgnSumV (true :: e) (v :: w) = sgnSumV e w + v := by
        simp [sgnSumV, sgnZ, add_comm]
      rw [this, nsq_add, List.map_cons, List.sum_cons]
      linarith
    · refine ⟨false :: e, by simp [he], ?_⟩
      have : sgnSumV (false :: e) (v :: w) = sgnSumV e w + -v := by
        simp [sgnSumV, sgnZ, add_comm]
      rw [this, nsq_sub, List.map_cons, List.sum_cons]
      linarith

theorem sq_le_nsq {k : ℕ} (c : Finset (Fin k)) (v : Fin k → ℤ) {j : Fin k} (hj : j ∈ c) :
    v j ^ 2 ≤ nsq c v :=
  Finset.single_le_sum (f := fun j => v j ^ 2) (fun i _ => sq_nonneg (v i)) hj

/-- A coordinate bound from a squared-norm bound. -/
theorem coord_le_of_nsq {k : ℕ} (c : Finset (Fin k)) (v : Fin k → ℤ) {j : Fin k} (hj : j ∈ c)
    (m : ℤ) (hm : 0 ≤ m) (h : nsq c v < (m + 1) ^ 2) : |v j| ≤ m := by
  have h1 := sq_le_nsq c v hj
  by_contra hc
  push Not at hc
  have h2 : (m + 1) ^ 2 ≤ |v j| ^ 2 := by nlinarith
  rw [sq_abs] at h2
  linarith

/-- Corollary in the form used below: signs with every coordinate in `c` at most `m`. -/
theorem greedy_coord {k : ℕ} (c : Finset (Fin k)) (w : List (Fin k → ℤ)) (m : ℤ) (hm : 0 ≤ m)
    (h : (w.map (nsq c)).sum < (m + 1) ^ 2) :
    ∃ e : List Bool, e.length = w.length ∧ nsq c (sgnSumV e w) ≤ (w.map (nsq c)).sum ∧
      ∀ j ∈ c, |sgnSumV e w j| ≤ m := by
  obtain ⟨e, he, hS⟩ := greedy_signs c w
  exact ⟨e, he, hS, fun j hj => coord_le_of_nsq c _ hj m hm (lt_of_le_of_lt hS h)⟩

/-! ## Signed sums: linearity, coordinatewise bound, parity -/

theorem listSum_apply {k : ℕ} (l : List (Fin k → ℤ)) (j : Fin k) :
    l.sum j = (l.map (fun v => v j)).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih]

theorem sgnSumV_apply {k : ℕ} (e : List Bool) (w : List (Fin k → ℤ)) (j : Fin k) :
    sgnSumV e w j = (List.zipWith (fun s v => sgnZ s * v j) e w).sum := by
  rw [sgnSumV, listSum_apply, List.map_zipWith]; rfl

theorem abs_sgnZ (s : Bool) : |sgnZ s| = 1 := by cases s <;> simp [sgnZ]

/-- `|Σ e_i x_i| ≤ Σ |x_i|` for any signs. -/
theorem abs_zipWith_sgn_le {α : Type*} (f : α → ℤ) (e : List Bool) (x : List α) :
    |(List.zipWith (fun s a => sgnZ s * f a) e x).sum| ≤ (x.map (fun a => |f a|)).sum := by
  induction x generalizing e with
  | nil => simp
  | cons a x ih =>
    cases e with
    | nil =>
      simp only [List.zipWith_nil_left, List.sum_nil, abs_zero]
      exact List.sum_nonneg (fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _)
    | cons s e =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_sgnZ, one_mul]
      linarith [ih e]

/-- `sgnZ s • v ≡ v` coordinatewise mod 2: the signed sum has the parity of the plain sum. -/
theorem sgnSumV_parity {k : ℕ} (e : List Bool) (w : List (Fin k → ℤ)) (he : e.length = w.length)
    (j : Fin k) : sgnSumV e w j ≡ w.sum j [ZMOD 2] := by
  induction w generalizing e with
  | nil => simp [sgnSumV]
  | cons v w ih =>
    cases e with
    | nil => simp at he
    | cons s e =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at he
      have := ih e he
      simp only [sgnSumV, List.zipWith_cons_cons, List.sum_cons, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at this ⊢
      cases s
      · simp only [sgnZ, Bool.false_eq_true, ite_false]
        have h2 : (-1 : ℤ) * v j ≡ v j [ZMOD 2] := by
          unfold Int.ModEq; rw [neg_one_mul, Int.neg_emod_two]
        exact h2.add this
      · simp only [sgnZ, ite_true, one_mul]
        exact (Int.ModEq.refl _).add this

theorem basisCoord_smul (a : ℤ) (v : Fin 4 → ℤ) (b : Fin 4) :
    basisCoord (a • v) b = a * basisCoord v b := by
  fin_cases b <;> simp [basisCoord] <;> ring

/-- `basisCoord` of a signed sum is the signed sum of the `basisCoord`s. -/
theorem basisCoord_sgnSumV (e : List Bool) (w : List (Fin 4 → ℤ)) :
    basisCoord (sgnSumV e w) = sgnSumV e (w.map basisCoord) := by
  induction w generalizing e with
  | nil => funext b; fin_cases b <;> simp [sgnSumV, basisCoord]
  | cons v w ih =>
    cases e with
    | nil => funext b; fin_cases b <;> simp [sgnSumV, basisCoord]
    | cons s e =>
      funext b
      have := congrFun (ih e) b
      simp only [sgnSumV, List.zipWith_cons_cons, List.sum_cons, List.map_cons] at this ⊢
      rw [basisCoord_add, basisCoord_smul, this]
      simp

/-- **Parity is sign-independent**: the targets of the signed X defect agree mod 2 with those of
the all-`+` defect (so `parity_fix` can be run before the signs are chosen). -/
theorem basisCoord_signed_parity (e : List Bool) (w : List (Fin 4 → ℤ)) (he : e.length = w.length)
    (b : Fin 4) : basisCoord (-sgnSumV e w) b ≡ basisCoord (-w.sum) b [ZMOD 2] := by
  rw [basisCoord_neg, basisCoord_neg, basisCoord_sgnSumV]
  have h := sgnSumV_parity e (w.map basisCoord) (by simp [he]) b
  have hs : (w.map basisCoord).sum b = basisCoord w.sum b := by
    rw [basisCoord_sum, listSum_apply, List.map_map]; rfl
  rw [hs] at h
  exact h.neg

/-! ## The X singles of M3 with signs -/

/-- Type of a gadget type. -/
abbrev Ty := (Fin 4 → ℤ) × (Fin 4 → ℤ)

/-- The X list with the two star singles appended. -/
def xItems (Y : List (Ty × Bool)) (s1 s2 : Bool) : List (Ty × Bool) :=
  Y ++ [(typStar, s1), (typStar, s2)]

/-- The signed X defect `Σ e_y · defX y`. -/
def sgnDefX (e : List Bool) (Z : List (Ty × Bool)) : Fin 4 → ℤ :=
  sgnSumV e (Z.map (fun y => defX y.1 y.2))

/-- The coordinate sets: `(e2, d5, d7)` and `(d5, d7)`. -/
def c3 : Finset (Fin 4) := {1, 2, 3}
def c2 : Finset (Fin 4) := {2, 3}

theorem nsq_c3 (v : Fin 4 → ℤ) : nsq c3 v = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [nsq, c3]; ring

theorem nsq_c2 (v : Fin 4 → ℤ) : nsq c2 v = v 2 ^ 2 + v 3 ^ 2 := by
  simp [nsq, c2]

/-- Largest squared `c`-norm of a single's `basisCoord` defect over both orientations. -/
def mN (c : Finset (Fin 4)) (ty : Ty) : ℤ :=
  max (nsq c (basisCoord (sDef ty false))) (nsq c (basisCoord (sDef ty true)))

/-- Explicit forms (for the kernel). -/
def mN3 (ty : Ty) : ℤ :=
  max ((basisCoord (sDef ty false) 1) ^ 2 + (basisCoord (sDef ty false) 2) ^ 2 +
      (basisCoord (sDef ty false) 3) ^ 2)
    ((basisCoord (sDef ty true) 1) ^ 2 + (basisCoord (sDef ty true) 2) ^ 2 +
      (basisCoord (sDef ty true) 3) ^ 2)

def mN2 (ty : Ty) : ℤ :=
  max ((basisCoord (sDef ty false) 2) ^ 2 + (basisCoord (sDef ty false) 3) ^ 2)
    ((basisCoord (sDef ty true) 2) ^ 2 + (basisCoord (sDef ty true) 3) ^ 2)

theorem mN_c3 : mN c3 = mN3 := by funext ty; simp only [mN, mN3, nsq_c3]
theorem mN_c2 : mN c2 = mN2 := by funext ty; simp only [mN, mN2, nsq_c2]

/-- **The squared-norm tables** (kernel-checked): over the 45 non-AB types plus twice the star,
`Σ mN3 = 1860 < 44²` and `Σ mN2 = 629 < 26²`. -/
theorem nsq_table3 : (nonABTypes.map mN3).sum + 2 * mN3 typStar = 1860 := by decide +kernel
theorem nsq_table2 : (nonABTypes.map mN2).sum + 2 * mN2 typStar = 629 := by decide +kernel

theorem mN_nonneg (c : Finset (Fin 4)) (ty : Ty) : 0 ≤ mN c ty :=
  (nsq_nonneg c _).trans (le_max_left _ _)

theorem nsq_le_mN (c : Finset (Fin 4)) (ty : Ty) (sw : Bool) :
    nsq c (basisCoord (defX ty sw)) ≤ mN c ty := by
  rw [defX_eq_sDef]; cases sw
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Sum over pairwise distinct non-AB types is at most the sum over all of them. -/
theorem sum_le_nonAB (f : Ty → ℤ) (hf : ∀ ty, 0 ≤ f ty) (Y : List (Ty × Bool))
    (hl : ∀ y ∈ Y, y.1 ∈ nonABTypes) (hnd : (Y.map Prod.fst).Nodup) :
    ((Y.map Prod.fst).map f).sum ≤ (nonABTypes.map f).sum := by
  obtain ⟨l, hl1, hl2⟩ := (hnd.subperm (fun ty hty => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hty; exact hl y hy) :
    (Y.map Prod.fst).Subperm nonABTypes)
  rw [← (hl1.map f).sum_eq]
  exact (hl2.map _).sum_le_sum (fun x hx => by
    obtain ⟨ty, -, rfl⟩ := List.mem_map.1 hx; exact hf ty)

/-- Σ over the X items of the squared norms is at most the table. -/
theorem xItems_nsq_le (c : Finset (Fin 4)) (Y : List (Ty × Bool)) (s1 s2 : Bool)
    (hl : ∀ y ∈ Y, y.1 ∈ nonABTypes) (hnd : (Y.map Prod.fst).Nodup) :
    (((xItems Y s1 s2).map (fun y => defX y.1 y.2)).map basisCoord |>.map (nsq c)).sum ≤
      (nonABTypes.map (mN c)).sum + 2 * mN c typStar := by
  have e : (((xItems Y s1 s2).map (fun y => defX y.1 y.2)).map basisCoord |>.map (nsq c)).sum =
      (Y.map (fun y => nsq c (basisCoord (defX y.1 y.2)))).sum +
        (nsq c (basisCoord (defX typStar s1)) + nsq c (basisCoord (defX typStar s2))) := by
    simp [xItems, List.map_map, Function.comp_def]
  have h1 : (Y.map (fun y => nsq c (basisCoord (defX y.1 y.2)))).sum ≤
      (Y.map (fun y => mN c y.1)).sum := List.sum_le_sum (fun y _ => nsq_le_mN c y.1 y.2)
  have h2 := sum_le_nonAB (mN c) (mN_nonneg c) Y hl hnd
  rw [List.map_map] at h2
  have h3 := nsq_le_mN c typStar s1
  have h4 := nsq_le_mN c typStar s2
  rw [e]
  exact le_of_le_of_eq (by simp only [Function.comp_def] at h2; linarith) rfl

/-- **Any signs keep M3's table**: for every coordinate `b`, `|basisCoord (−R) b| ≤ tgtT b`
whatever the signs (the table is a sum of absolute values). -/
theorem signed_le_tgt (e : List Bool) (Y : List (Ty × Bool)) (s1 s2 : Bool)
    (hl : ∀ y ∈ Y, y.1 ∈ nonABTypes) (hnd : (Y.map Prod.fst).Nodup) (b : Fin 4) :
    |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ tgtT b := by
  rw [basisCoord_neg, abs_neg, sgnDefX, basisCoord_sgnSumV, sgnSumV_apply]
  refine (abs_zipWith_sgn_le (fun v : Fin 4 → ℤ => v b) e _).trans ?_
  have e : ((((xItems Y s1 s2).map (fun y => defX y.1 y.2)).map basisCoord).map
      (fun v => |v b|)).sum =
      (Y.map (fun y => |basisCoord (sDef y.1 y.2) b|)).sum +
        (|basisCoord (sDef typStar s1) b| + |basisCoord (sDef typStar s2) b|) := by
    simp [xItems, List.map_map, Function.comp_def, defX_eq_sDef]
  have h1 : (Y.map (fun y => |basisCoord (sDef y.1 y.2) b|)).sum ≤
      (Y.map (fun y => mB y.1 b)).sum := List.sum_le_sum (fun y _ => abs_sDef_le y.1 y.2 b)
  have h2 := sum_le_nonAB (fun ty => mB ty b) (fun ty => mB_nonneg ty b) Y hl hnd
  rw [List.map_map] at h2
  simp only [Function.comp_def] at h2
  have h3 := abs_sDef_le typStar s1 b
  have h4 := abs_sDef_le typStar s2 b
  have ht := tgt_table b
  rw [e]
  linarith

/-- **Greedy X targets, generic in the coordinate set.** -/
theorem target_bound_greedy (c : Finset (Fin 4)) (m : ℤ) (hm : 0 ≤ m)
    (htab : (nonABTypes.map (mN c)).sum + 2 * mN c typStar < (m + 1) ^ 2)
    (Y : List (Ty × Bool)) (s1 s2 : Bool)
    (hl : ∀ y ∈ Y, y.1 ∈ nonABTypes) (hnd : (Y.map Prod.fst).Nodup) :
    ∃ e : List Bool, e.length = Y.length + 2 ∧
      nsq c (basisCoord (-sgnDefX e (xItems Y s1 s2))) ≤
        (nonABTypes.map (mN c)).sum + 2 * mN c typStar ∧
      (∀ b ∈ c, |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ m) ∧
      (∀ b, |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ tgtT b) := by
  set w := ((xItems Y s1 s2).map (fun y => defX y.1 y.2)).map basisCoord with hw
  have hT := xItems_nsq_le c Y s1 s2 hl hnd
  obtain ⟨e, he, hS, hc⟩ := greedy_coord c w m hm (lt_of_le_of_lt hT htab)
  have hlen : e.length = Y.length + 2 := by rw [he, hw]; simp [xItems]
  have key : basisCoord (-sgnDefX e (xItems Y s1 s2)) = -sgnSumV e w := by
    funext b
    rw [basisCoord_neg, sgnDefX, basisCoord_sgnSumV]; rfl
  have hneg : nsq c (-sgnSumV e w) = nsq c (sgnSumV e w) := by simp [nsq]
  refine ⟨e, hlen, ?_, ?_, fun b => signed_le_tgt e Y s1 s2 hl hnd b⟩
  · rw [key, hneg]; exact hS.trans hT
  · intro b hb; rw [key, Pi.neg_apply, abs_neg]; exact hc b hb

/-- **Greedy in `(e2, d5, d7)`: targets `(310, 43, 43, 43)`** and `t₁² + t₂² + t₃² ≤ 1860`. -/
theorem target_bound_greedy3 (Y : List (Ty × Bool)) (s1 s2 : Bool)
    (hl : ∀ y ∈ Y, y.1 ∈ nonABTypes) (hnd : (Y.map Prod.fst).Nodup) :
    ∃ e : List Bool, e.length = Y.length + 2 ∧
      (∀ b, |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ (![310, 43, 43, 43] : Fin 4 → ℤ) b) ∧
      (basisCoord (-sgnDefX e (xItems Y s1 s2)) 1) ^ 2 +
        (basisCoord (-sgnDefX e (xItems Y s1 s2)) 2) ^ 2 +
        (basisCoord (-sgnDefX e (xItems Y s1 s2)) 3) ^ 2 ≤ 1860 := by
  have htab : (nonABTypes.map (mN c3)).sum + 2 * mN c3 typStar = 1860 := by
    rw [mN_c3]; exact nsq_table3
  obtain ⟨e, he, hS, hc, ht⟩ := target_bound_greedy c3 43 (by norm_num) (by rw [htab]; norm_num)
    Y s1 s2 hl hnd
  refine ⟨e, he, ?_, ?_⟩
  · intro b
    fin_cases b
    · exact ht 0
    · exact hc 1 (by simp [c3])
    · exact hc 2 (by simp [c3])
    · exact hc 3 (by simp [c3])
  · rw [← nsq_c3, ← htab]; exact hS

/-- **Greedy in `(d5, d7)`: targets `(310, 221, 25, 25)`** and `t₂² + t₃² ≤ 629`. -/
theorem target_bound_greedy2 (Y : List (Ty × Bool)) (s1 s2 : Bool)
    (hl : ∀ y ∈ Y, y.1 ∈ nonABTypes) (hnd : (Y.map Prod.fst).Nodup) :
    ∃ e : List Bool, e.length = Y.length + 2 ∧
      (∀ b, |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ (![310, 221, 25, 25] : Fin 4 → ℤ) b) ∧
      (basisCoord (-sgnDefX e (xItems Y s1 s2)) 2) ^ 2 +
        (basisCoord (-sgnDefX e (xItems Y s1 s2)) 3) ^ 2 ≤ 629 := by
  have htab : (nonABTypes.map (mN c2)).sum + 2 * mN c2 typStar = 629 := by
    rw [mN_c2]; exact nsq_table2
  obtain ⟨e, he, hS, hc, ht⟩ := target_bound_greedy c2 25 (by norm_num) (by rw [htab]; norm_num)
    Y s1 s2 hl hnd
  refine ⟨e, he, ?_, ?_⟩
  · intro b
    fin_cases b
    · exact ht 0
    · exact ht 1
    · exact hc 2 (by simp [c2])
    · exact hc 3 (by simp [c2])
  · rw [← nsq_c2, ← htab]; exact hS

/-! ## Drop-in form of `M3I.TargetSpec` with signs -/

/-- `M3I.TargetSpec` with signs: at most 45 non-AB types, and the singles (pairwise distinct non-AB
types, any orientations, plus two star singles) admit signs `e` (one per item of `xItems`) with
`|basisCoord (−R) b| ≤ T b`, `R = Σ e_y · defX y`. -/
def TargetSpecG (T : Fin 4 → ℤ) : Prop :=
  (tyAll.filter (fun T => T ≠ typAB1 ∧ T ≠ typAB2 ∧ T ≠ typAB3)).card ≤ 45 ∧
  ∀ (Y : List (Ty × Bool)) (s1 s2 : Bool),
    (Y.map Prod.fst).Nodup →
    (∀ y ∈ Y, y.1 ∈ tyAll ∧ y.1 ≠ typAB1 ∧ y.1 ≠ typAB2 ∧ y.1 ≠ typAB3) →
    ∃ e : List Bool, e.length = Y.length + 2 ∧
      ∀ b, |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ T b

theorem mem_nonAB_of_tyAll {T : Ty} (hT : T ∈ tyAll) (h1 : T ≠ typAB1) (h2 : T ≠ typAB2)
    (h3 : T ≠ typAB3) : T ∈ nonABTypes := by
  rcases Finset.mem_insert.1 hT with rfl | hT
  · exact absurd rfl h1
  · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hT)
    exact mem_nonABTypes (Or.inl hτ) (by simp [isAB, h1, h2, h3])

theorem targetSpecG_of (T : Fin 4 → ℤ)
    (h : ∀ (Y : List (Ty × Bool)) (s1 s2 : Bool), (∀ y ∈ Y, y.1 ∈ nonABTypes) →
      (Y.map Prod.fst).Nodup → ∃ e : List Bool, e.length = Y.length + 2 ∧
        ∀ b, |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ T b) : TargetSpecG T :=
  ⟨targetSpec.1, fun Y s1 s2 hnd hY =>
    h Y s1 s2 (fun y hy => mem_nonAB_of_tyAll (hY y hy).1 (hY y hy).2.1 (hY y hy).2.2.1
      (hY y hy).2.2.2) hnd⟩

/-- **Node T with greedy signs, `(310, 43, 43, 43)`.** -/
theorem targetSpecG3 : TargetSpecG ![310, 43, 43, 43] :=
  targetSpecG_of _ (fun Y s1 s2 hl hnd => by
    obtain ⟨e, he, h, -⟩ := target_bound_greedy3 Y s1 s2 hl hnd; exact ⟨e, he, h⟩)

/-- **Node T with greedy signs, `(310, 221, 25, 25)`.** -/
theorem targetSpecG2 : TargetSpecG ![310, 221, 25, 25] :=
  targetSpecG_of _ (fun Y s1 s2 hl hnd => by
    obtain ⟨e, he, h, -⟩ := target_bound_greedy2 Y s1 s2 hl hnd; exact ⟨e, he, h⟩)

/-! ## The sign is realisable in the QG model -/

/-- **Signed singles.** Gadgets with a square, an orientation `sw` and a sign `s` each: `mkQG … sw s s`
has defect `sgnZ s • dX`. Generalises `plus_gadgets` (all `s = true`). -/
theorem signed_gadgets :
    ∀ (X : List ((Tile × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Bool × Bool)),
      (∀ x ∈ X, GOk x.1 ∧ IsSq x.2.1) →
      ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧
        (gs.map QG.defZ).sum = (X.map (fun x => sgnZ x.2.2.2 • dX (x.1, x.2.1) x.2.2.1)).sum ∧
        (gs.flatMap QG.nums).Perm (X.flatMap (fun x => gadNums x.1.1 x.1.2 ++ sqList x.2.1))
  | [], _ => ⟨[], by simp, by simp, by simp⟩
  | x :: X, hX => by
    obtain ⟨gs, hok, hsum, hperm⟩ := signed_gadgets X (fun y hy => hX y (by simp [hy]))
    obtain ⟨⟨hτ, hk⟩, hq⟩ := hX x (by simp)
    refine ⟨mkQG x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 x.2.2.2 :: gs, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact mkQG_ok hτ hk hq _ _ _
      · exact hok g hg
    · simp only [List.map_cons, List.sum_cons, hsum]
      rw [mkQG_defZ hτ hk hq]
      congr 1
      simp only [dX, ish, Tile.typ, smul_add, smul_smul]
    · simp only [List.flatMap_cons]
      exact (mkQG_nums _ _ _ hq _ _ _).append hperm

/-- Gadget level: with blocks, the signed `dX` sum of the gadget list is `sgnDefX` of the types. -/
theorem signed_dX_blk (Z : List (GS × Bool)) (e : List Bool) (hblk : ∀ z ∈ Z, IsBlk z.1.2) :
    (List.zipWith (fun s z => sgnZ s • dX z.1 z.2) e Z).sum =
      sgnDefX e (Z.map (fun z => (z.1.1.1.typ, z.2))) := by
  induction Z generalizing e with
  | nil => simp [sgnDefX, sgnSumV]
  | cons z Z ih =>
    cases e with
    | nil => simp [sgnDefX, sgnSumV]
    | cons s e =>
      have := ih e (fun y hy => hblk y (by simp [hy]))
      simp only [sgnDefX, sgnSumV] at this ⊢
      simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, this]
      rw [dX_blk _ _ (hblk z (by simp)), defX_eq_sDef]

end W0
end PowerProducts

#print axioms PowerProducts.W0.greedy_signs
#print axioms PowerProducts.W0.target_bound_greedy3
#print axioms PowerProducts.W0.target_bound_greedy2
#print axioms PowerProducts.W0.targetSpecG3
#print axioms PowerProducts.W0.targetSpecG2
#print axioms PowerProducts.W0.signed_gadgets
#print axioms PowerProducts.W0.basisCoord_signed_parity
#print axioms PowerProducts.W0.signed_dX_blk
