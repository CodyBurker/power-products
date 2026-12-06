import PowerProducts.M3Specs
import PowerProducts.LemmaZM3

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
      rw [PowerProducts.dX_blk _ _ (hblk z (by simp)), defX_eq_sDef]

/-! ## Signs for the singles with the star `xs` kept at sign `+` (orientation `f4` free)

In `absorb_m3` the star single `xs` gets its orientation `f4` from `parity_fix` *after* the X list
is fixed. So the signs must work for both `f4`: run the greedy with `f4 = false`, normalise the
last sign to `+` (global flip), and pay `|basisCoord (defX typStar true − defX typStar false)|
= (1, 1, 0, 1)` for `f4 = true`. -/

theorem sgnSumV_append {k : ℕ} (e1 e2 : List Bool) (w1 w2 : List (Fin k → ℤ))
    (h : e1.length = w1.length) : sgnSumV (e1 ++ e2) (w1 ++ w2) = sgnSumV e1 w1 + sgnSumV e2 w2 := by
  simp only [sgnSumV, List.zipWith_append h, List.sum_append]

theorem sgnSumV_not {k : ℕ} (e : List Bool) (w : List (Fin k → ℤ)) :
    sgnSumV (e.map not) w = -sgnSumV e w := by
  induction w generalizing e with
  | nil => simp [sgnSumV]
  | cons v w ih =>
    cases e with
    | nil => simp [sgnSumV]
    | cons s e =>
      have := ih e
      simp only [sgnSumV] at this ⊢
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, this, neg_add]
      cases s <;> simp [sgnZ]

/-- Signed singles with the last item (the star `xs`, orientation `f4`) at sign `+`: the target
table `T` holds for both `f4`. -/
def TSig (T : Fin 4 → ℤ) : Prop :=
  ∀ Y : List (Ty × Bool), (∀ y ∈ Y, y.1 ∈ nonABTypes) → (Y.map Prod.fst).Nodup →
    ∃ e : List Bool, e.length = Y.length + 1 ∧
      ∀ (f4 : Bool) (b : Fin 4), |basisCoord (-sgnDefX (e ++ [true]) (xItems Y false f4)) b| ≤ T b

theorem sgnDefX_f4 (e : List Bool) (Y : List (Ty × Bool)) (he : e.length = Y.length + 1) (f4 : Bool) :
    sgnDefX (e ++ [true]) (xItems Y false f4) =
      sgnDefX (e ++ [true]) (xItems Y false false) + (defX typStar f4 - defX typStar false) := by
  have hx : ∀ f, xItems Y false f = (Y ++ [(typStar, false)]) ++ [(typStar, f)] := by
    intro f; simp [xItems]
  simp only [sgnDefX, hx, List.map_append]
  rw [sgnSumV_append _ _ _ _ (by simp [he]), sgnSumV_append _ _ _ _ (by simp [he])]
  simp [sgnSumV, sgnZ]

theorem star_diff (f4 : Bool) (b : Fin 4) :
    |basisCoord (defX typStar f4 - defX typStar false) b| ≤ (![1, 1, 0, 1] : Fin 4 → ℤ) b := by
  cases f4 <;> fin_cases b <;> simp [defX, typStar, basisCoord] <;> norm_num

/-- `TSig` from the greedy bound on the coordinates `c` (bound `m`); other coordinates keep
M3's table `tgtT`. -/
theorem tsig_of (c : Finset (Fin 4)) (m : ℤ) (hm : 0 ≤ m)
    (htab : (nonABTypes.map (mN c)).sum + 2 * mN c typStar < (m + 1) ^ 2) (T : Fin 4 → ℤ)
    (hT : ∀ b, b ∈ c → m + (![1, 1, 0, 1] : Fin 4 → ℤ) b ≤ T b) (hT' : ∀ b, b ∉ c → tgtT b ≤ T b) :
    TSig T := by
  intro Y hl hnd
  set w := ((xItems Y false false).map (fun y => defX y.1 y.2)).map basisCoord with hw
  have hTab := xItems_nsq_le c Y false false hl hnd
  obtain ⟨e', he', -, hc⟩ := greedy_coord c w m hm (lt_of_le_of_lt hTab htab)
  have hlw : w.length = Y.length + 2 := by rw [hw]; simp [xItems]
  -- normalise the last sign to `true`
  obtain ⟨e, he, hcoord⟩ : ∃ e : List Bool, e.length = Y.length + 1 ∧
      ∀ b ∈ c, |sgnSumV (e ++ [true]) w b| ≤ m := by
    rcases List.eq_nil_or_concat e' with h | ⟨e0, x, rfl⟩
    · subst h; simp only [List.length_nil] at he'; omega
    · have he0 : e0.length = Y.length + 1 := by simp at he'; omega
      cases x
      · refine ⟨e0.map not, by simpa using he0, fun b hb => ?_⟩
        have : e0.map not ++ [true] = (e0 ++ [false]).map not := by simp
        rw [this, sgnSumV_not, Pi.neg_apply, abs_neg]
        simpa [List.concat_eq_append] using hc b hb
      · exact ⟨e0, he0, by simpa [List.concat_eq_append] using hc⟩
  have key : ∀ b, basisCoord (-sgnDefX (e ++ [true]) (xItems Y false false)) b =
      -sgnSumV (e ++ [true]) w b := by
    intro b
    rw [basisCoord_neg, sgnDefX, basisCoord_sgnSumV]
  refine ⟨e, he, fun f4 b => ?_⟩
  by_cases hb : b ∈ c
  · rw [sgnDefX_f4 e Y he f4, neg_add, basisCoord_add, key, basisCoord_neg]
    have h1 := hcoord b hb
    have h2 := star_diff f4 b
    have h3 := hT b hb
    have := abs_add_le (-sgnSumV (e ++ [true]) w b)
      (-basisCoord (defX typStar f4 - defX typStar false) b)
    rw [abs_neg, abs_neg] at this
    linarith
  · exact (signed_le_tgt (e ++ [true]) Y false f4 hl hnd b).trans (hT' b hb)

/-- **Greedy in `(e2, d5, d7)`, star orientation free: `(310, 44, 43, 44)`.** -/
theorem tsig3 : TSig ![310, 44, 43, 44] := by
  refine tsig_of c3 43 (by norm_num) (by rw [mN_c3, nsq_table3]; norm_num) _ ?_ ?_
  · intro b hb; fin_cases b <;> simp_all [c3]
  · intro b hb; fin_cases b <;> simp_all [c3, tgtT]

/-- **Greedy in `(d5, d7)`, star orientation free: `(310, 221, 25, 26)`.** -/
theorem tsig2 : TSig ![310, 221, 25, 26] := by
  refine tsig_of c2 25 (by norm_num) (by rw [mN_c2, nsq_table2]; norm_num) _ ?_ ?_
  · intro b hb; fin_cases b <;> simp_all [c2]
  · intro b hb; fin_cases b <;> simp_all [c2, tgtT]

/-! ## Signs realised by reversed tiles

Reversing a tile `(t1, t2, t3, t4) ↦ (t4, t3, t2, t1)` keeps its cells and the tile relation and
negates its type, hence the defect of the gadget. So a single with sign `−` is a single with sign
`+` on the reversed tile, and `absorb_m3` (signs `+` only) can be used unchanged. -/

def tileRev (τ : Tile) : Tile := ⟨τ.t4, τ.t3, τ.t2, τ.t1⟩

theorem V4.add_comm' (v w : V4) : V4.add v w = V4.add w v := by
  obtain ⟨a, b, c, d⟩ := v; obtain ⟨a', b', c', d'⟩ := w
  simp only [V4.add, Prod.mk.injEq]; omega

theorem tileRev_rel {τ : Tile} (h : τ.Rel) : (tileRev τ).Rel := by
  unfold Tile.Rel tileRev at *
  simp only
  rw [V4.add_comm' τ.t4, V4.add_comm' τ.t3, h]

theorem tileRev_typ {τ : Tile} (h : τ.Rel) : (tileRev τ).typ = (-τ.typ.1, -τ.typ.2) := by
  have h' := congrArg V4.toZ h
  rw [V4.toZ_add, V4.toZ_add] at h'
  simp only [Tile.typ, tileRev, Prod.mk.injEq]
  constructor
  · ext i; have := congrFun h' i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at this ⊢; linarith
  · ext i; have := congrFun h' i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at this ⊢; linarith

theorem gadNums_rev (τ : Tile) (k : ℕ) : (gadNums (tileRev τ) k).Perm (gadNums τ k) := by
  simp only [gadNums, Tile.cells, tileRev, List.map_cons, List.map_nil]
  exact List.perm_iff_count.2 (fun a => by simp only [List.count_cons, List.count_nil]; omega)

/-- The gadget with sign `s`: itself for `+`, the reversed tile for `−`. -/
def sgf (s : Bool) (g : Tile × ℕ) : Tile × ℕ := if s then g else (tileRev g.1, g.2)

theorem sgf_ok {s : Bool} {g : Tile × ℕ} (h : GOk g) : GOk (sgf s g) := by
  cases s
  · exact ⟨tileRev_rel h.1, h.2⟩
  · exact h

theorem dX_sgf (s : Bool) (g : Tile × ℕ) (hg : GOk g) (q : Quad) (sw : Bool) :
    dX (sgf s g, q) sw = sgnZ s • dX (g, q) sw := by
  cases s
  · simp only [sgf, dX, Bool.false_eq_true, ite_false, tileRev_typ hg.1, sgnZ, smul_neg,
      neg_smul, one_smul, neg_add]
  · simp [sgf, sgnZ]

theorem sum_dX_sgf : ∀ (e : List Bool) (G : List (Tile × ℕ)) (Q : List Quad),
    e.length = G.length → G.length = Q.length → (∀ g ∈ G, GOk g) → (∀ q ∈ Q, IsBlk q) →
    (((List.zipWith sgf e G).zip Q).map (fun p => dX p false)).sum =
      sgnSumV e (G.map (fun g => defX g.1.typ false))
  | [], [], [], _, _, _, _ => by simp [sgnSumV]
  | s :: e, g :: G, q :: Q, h1, h2, hG, hQ => by
    have ih := sum_dX_sgf e G Q (by simpa using h1) (by simpa using h2)
      (fun x hx => hG x (by simp [hx])) (fun x hx => hQ x (by simp [hx]))
    simp only [sgnSumV] at ih ⊢
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, ih]
    rw [dX_sgf s g (hG g (by simp)) q false, M3I.dX_blk (g, q) (hQ q (by simp)) false]
  | [], _ :: _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _, _ => by simp at h1
  | [], [], _ :: _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2

theorem pmS_sgf : ∀ (e : List Bool) (G : List (Tile × ℕ)) (Q : List Quad),
    pmS ((List.zipWith sgf e G).zip Q) = pmS ((G.take e.length).zip Q)
  | [], G, Q => by simp
  | _ :: _, [], Q => by simp
  | _ :: _, _ :: _, [] => by simp
  | s :: e, g :: G, q :: Q => by
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, pmS_cons, List.length_cons,
      List.take_succ_cons, pmS_sgf e G Q]
    congr 2
    cases s
    · exact Multiset.coe_eq_coe.2 (gadNums_rev g.1 g.2)
    · rfl

/-! ## `ZSpecW` with greedy signs -/

/-- Verbatim copy of `W1.ZSpecW` (`research/m4/structure/lean/W1Interfaces.lean`, commit 908e909):
`M3I.ZSpec` with the twin count `tw` and the table `(c₁, c₂, c₃)` as parameters. -/
def ZSpecW (tw : List Quad → ℕ) (c₁ c₂ c₃ : ℕ) : Prop :=
  ∀ (gads : List (Tile × ℕ)) (blk0 : Quad) (Lad Fill Rest : List Quad),
    (∀ g ∈ gads, GOk g ∧ g.1.typ ∈ tyAll) →
    (∀ q ∈ blk0 :: (Lad ++ Fill ++ Rest), SqN q) →
    IsBlk blk0 → (∀ q ∈ Lad, q.2.1 = q.1 + 1) → (∀ q ∈ Fill, IsBlk q) → 50 ≤ Fill.length →
    33 ≤ Lad.length →
    (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) →
    310 ≤ (Lad.map sqQ).sum →
    (∀ q ∈ Rest, 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 1) →
    (Rest.filter (fun q => 10 < sqP q)).length ≤ 1 →
    gads.length = 1 + Lad.length + Fill.length + Rest.length →
    2 ≤ cntTy gads typStar →
    c₁ ≤ cntTy gads typAB1 → c₂ ≤ cntTy gads typAB2 → c₃ ≤ cntTy gads typAB3 →
    tw Rest + Lad.length + 5 ≤ cntTy gads typAB1 + cntTy gads typAB2 + cntTy gads typAB3 →
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
      (gs.flatMap QG.nums).Perm
        (gads.flatMap (fun g => gadNums g.1 g.2) ++ (blk0 :: (Lad ++ Fill ++ Rest)).flatMap sqList)

theorem sgnSumV_snoc_true {k : ℕ} (e : List Bool) (W : List (Fin k → ℤ)) (v : Fin k → ℤ)
    (h : e.length = W.length) : sgnSumV (e ++ [true]) (W ++ [v]) = sgnSumV e W + v := by
  rw [sgnSumV_append _ _ _ _ h]; simp [sgnSumV, sgnZ]

theorem sgf_all_ok : ∀ (e : List Bool) (G : List (Tile × ℕ)), (∀ g ∈ G, GOk g) →
    ∀ g ∈ List.zipWith sgf e G, GOk g
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | s :: e, g :: G, h => by
    intro x hx
    simp only [List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact sgf_ok (h g (by simp))
    · exact sgf_all_ok e G (fun y hy => h y (by simp [hy])) x hx

/-- **Z with greedy X signs.** `lemmaZ_m3` with the X singles signed by `TSig` (signs realised by
reversed tiles, `sgf`); the target table becomes `(310, c₁, c₂, c₃)`. -/
theorem zSpecW_of_tsig (c₁ c₂ c₃ : ℕ) (hc : 22 ≤ c₁ ∧ 21 ≤ c₂ ∧ 21 ≤ c₃)
    (hts : TSig ![310, (c₁ : ℤ), c₂, c₃]) : ZSpecW twinlessNB c₁ c₂ c₃ := by
  intro gads blk0 Lad Fill Rest hg hsq hb0 hLad hFill hFl hLl hC hS hRest hR1 hlen hst h1 h2 h3
    hT
  obtain ⟨hc1, hc2, hc3⟩ := hc
  obtain ⟨tc, -⟩ := targetSpec
  obtain ⟨G1, G2, G3, Gl, GP1, s1, s2, eG, lG, lG1, lG2, lG3, tG1, tG2, tG3, tGP, ndGl, tGl,
    ok1, ok2, st1, st2⟩ := gad_split gads hg hst
  rw [← lG1, ← lG2, ← lG3] at hT
  rw [← lG1] at h1
  rw [← lG2] at h2
  rw [← lG3] at h3
  have hGl : Gl.length ≤ 45 :=
    (lz_nodup_len (fun g : Tile × ℕ => g.1.typ) Gl _ ndGl (fun g hg' => by
      obtain ⟨-, a, b, c, d⟩ := tGl g hg'
      exact Finset.mem_filter.2 ⟨a, b, c, d⟩)).trans tc
  obtain ⟨Cl, hCp, hCc⟩ := hC
  -- facts on all squares
  have pLad : ∀ q ∈ Lad, SqN q ∧ sqP q = 1 := fun q h =>
    ⟨hsq q (by simp [h]), by have := hLad q h; unfold sqP; omega⟩
  have pRest : ∀ q ∈ Rest, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 1 := fun q h =>
    ⟨hsq q (by simp [h]), hRest q h⟩
  have pFill : ∀ q ∈ Fill, SqN q ∧ IsBlk q ∧ sqP q = 1 ∧ sqQ q = 2 := fun q h =>
    ⟨hsq q (by simp [h]), hFill q h, by have := (hFill q h).2.1; unfold sqP; omega,
      by have := (hFill q h).2.2; unfold sqQ; omega⟩
  -- the filler blocks: X blocks, xs block, three flip blocks, the rest `F'`
  obtain ⟨FX, Ft, rfl, lFX, lF⟩ := lz_splitAt Fill (Gl.length + 1) (by omega)
  obtain ⟨bx, Ft1, rfl, l1⟩ := lz_consAt Ft (by omega)
  obtain ⟨fb1, Ft2, rfl, l2⟩ := lz_consAt Ft1 (by omega)
  obtain ⟨fb2, Ft3, rfl, l3⟩ := lz_consAt Ft2 (by omega)
  obtain ⟨fb3, F', rfl, l4⟩ := lz_consAt Ft3 (by omega)
  have pF : ∀ q ∈ F', SqN q ∧ IsBlk q ∧ sqP q = 1 ∧ sqQ q = 2 := fun q h => pFill q (by simp [h])
  -- twin pairs among `U = F' ++ Rest`
  obtain ⟨QP, QL, hUperm, hQkey, hQnd⟩ := exists_key_pairs ish (F' ++ Rest)
  change (F' ++ Rest).Perm (flatP QP ++ QL) at hUperm
  have hQL := twin_count F' Rest (fun q h => (pF q h).2.1) QP QL
    hUperm hQkey hQnd
  have lU := hUperm.length_eq
  simp only [List.length_append, flatP_len] at lU
  simp only [List.length_append, List.length_cons] at hlen lG lF
  obtain ⟨QPc, QPs, rfl, lQc, lQs⟩ := lz_splitAt QP GP1.length (by omega)
  have pU : ∀ q ∈ F' ++ Rest, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 2 := by
    intro q h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a, -, b, c⟩ := pF q h; exact ⟨a, by omega, by omega, by omega⟩
    · obtain ⟨a, b, c, d⟩ := pRest q h; exact ⟨a, b, c, by omega⟩
  obtain ⟨mQP, mQL⟩ := mem_of_perm_flat hUperm
  -- exact cancellation of the non-AB pairs
  obtain ⟨gsC, okC, sumC, permC⟩ := cancel_pairs GP1 QPc lQc.symm tGP (fun p hp => by
    have hp' : p ∈ QPc ++ QPs := List.mem_append_left _ hp
    exact ⟨(pU _ (mQP p hp').1).1.1, (pU _ (mQP p hp').2).1.1, hQkey p hp'⟩)
  -- the ladder: 11 one-squares per family
  obtain ⟨L1, Lt, rfl, lL1, lLt⟩ := lz_splitAt Lad 11 (by omega)
  obtain ⟨L2, Lt2, rfl, lL2, lLt2⟩ := lz_splitAt Lt 11 (by omega)
  obtain ⟨L3, L', rfl, lL3, lL'⟩ := lz_splitAt Lt2 11 (by omega)
  -- the AB gadgets: rung-0 gadget, flip gadgets, the rest
  obtain ⟨gr0, G1a, rfl, lg1⟩ := lz_consAt G1 (by omega)
  obtain ⟨gb1, G1', rfl, lg2⟩ := lz_consAt G1a (by omega)
  obtain ⟨gb2, G2', rfl, lg3⟩ := lz_consAt G2 (by omega)
  obtain ⟨gb3, G3', rfl, lg4⟩ := lz_consAt G3 (by omega)
  -- the other absorber squares
  obtain ⟨O1, Ot, hO, lO1, lOt⟩ := lz_splitAt (L' ++ QL ++ flatP QPs) (G1'.length - 11)
    (by simp only [List.length_append, flatP_len]; omega)
  simp only [List.length_append, flatP_len] at lOt
  obtain ⟨O2, O3, hO', lO2, lO3⟩ := lz_splitAt Ot (G2'.length - 11) (by omega)
  have lOs := congrArg List.length hO
  simp only [List.length_append, flatP_len] at lOs
  have hQall : (L1 ++ O1 ++ (L2 ++ O2) ++ (L3 ++ O3)).Perm
      ((L1 ++ (L2 ++ (L3 ++ L'))) ++ (QL ++ flatP QPs)) := by
    refine List.perm_iff_count.2 (fun a => ?_)
    have c1 := congrArg (List.count a) hO
    have c2 := congrArg (List.count a) hO'
    simp only [List.count_append] at c1 c2 ⊢
    omega
  have hPU : (F' ++ Rest).Perm (flatP QPc ++ (QL ++ flatP QPs)) := by
    refine hUperm.trans (List.perm_iff_count.2 (fun a => ?_))
    simp only [flatP_append, List.count_append]
    omega
  have mW : ∀ q ∈ QL ++ flatP QPs, q ∈ F' ++ Rest := fun q h =>
    hPU.symm.subset (List.mem_append_right _ h)
  have hsubW : (QL ++ flatP QPs).Subperm (F' ++ Rest) :=
    (List.sublist_append_right (flatP QPc) _).subperm.trans hPU.symm.subperm
  have pW : ∀ q ∈ (L1 ++ (L2 ++ (L3 ++ L'))) ++ (QL ++ flatP QPs),
      SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 := by
    intro q h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a, b⟩ := pLad q h; exact ⟨a, by omega, by omega⟩
    · obtain ⟨a, b, c, -⟩ := pU q (mW q h); exact ⟨a, b, c⟩
  -- the singles: greedy signs (realised by reversed tiles) and their targets
  obtain ⟨e, he, hbd⟩ := hts (Gl.map (fun g => (g.1.typ, false)))
    (fun y hy => by
      obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hy
      obtain ⟨-, a, b, c, d⟩ := tGl g hg'
      exact mem_nonAB_of_tyAll a b c d)
    (by simpa [List.map_map, Function.comp_def] using ndGl)
  simp only [List.length_map] at he
  have okGl2 : ∀ g ∈ Gl ++ [s2], GOk g := by
    intro g h
    rcases List.mem_append.1 h with h | h
    · exact (tGl _ h).1
    · rw [List.mem_singleton.1 h]; exact ok2
  have hXok : ∀ p ∈ (s1, bx) :: (List.zipWith sgf e (Gl ++ [s2])).zip FX, GOk p.1 ∧ IsBlk p.2 := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨ok1, (pFill bx (by simp)).2.1⟩
    · have hm := List.of_mem_zip hp
      refine ⟨sgf_all_ok e _ okGl2 _ hm.1, (pFill p.2 (by simp [hm.2])).2.1⟩
  have hTX : ∀ f4 : Bool, ∀ b, |basisCoord (-((((List.zipWith sgf e (Gl ++ [s2])).zip FX).map
      (fun p => dX p false)).sum + dX (s1, bx) f4)) b| ≤ (![310, (c₁ : ℤ), c₂, c₃] : Fin 4 → ℤ) b := by
    intro f4 b
    have e1 : (((List.zipWith sgf e (Gl ++ [s2])).zip FX).map (fun p => dX p false)).sum +
        dX (s1, bx) f4 = sgnDefX (e ++ [true]) (xItems (Gl.map (fun g => (g.1.typ, false))) false f4) := by
      rw [sum_dX_sgf e (Gl ++ [s2]) FX (by simp; omega) (by simp; omega) okGl2
        (fun q h => (pFill q (by simp [h])).2.1), M3I.dX_blk (s1, bx) (pFill bx (by simp)).2.1 f4]
      have hx : xItems (Gl.map (fun g => (g.1.typ, false))) false f4 =
          (Gl.map (fun g => (g.1.typ, false)) ++ [(typStar, false)]) ++ [(typStar, f4)] := by
        simp [xItems]
      rw [sgnDefX, hx]
      simp only [st1, st2, List.map_append, List.map_cons, List.map_nil]
      rw [sgnSumV_snoc_true _ _ _ (by simp; omega)]
      simp [List.map_map, Function.comp_def]
    rw [e1]
    exact hbd f4 b
  -- the absorber
  obtain ⟨gsA, okA, sumA, eA⟩ := absorb_m3 ((List.zipWith sgf e (Gl ++ [s2])).zip FX) (s1, bx) (gb1, fb1) (gb2, fb2)
    (gb3, fb3) (gr0, blk0) G1' G2' G3' (L1 ++ O1) (L2 ++ O2) (L3 ++ O3) ![310, (c₁ : ℤ), c₂, c₃]
    hXok st1
    ⟨(tG1 gb1 (by simp)).1, (tG1 gb1 (by simp)).2, (pFill fb1 (by simp)).2.1⟩
    ⟨(tG1 gr0 (by simp)).1, (tG1 gr0 (by simp)).2, hb0⟩
    ⟨(tG2 gb2 (by simp)).1, (tG2 gb2 (by simp)).2, (pFill fb2 (by simp)).2.1⟩
    ⟨(tG3 gb3 (by simp)).1, (tG3 gb3 (by simp)).2, (pFill fb3 (by simp)).2.1⟩
    (fun g h => tG1 g (by simp [h])) (fun g h => tG2 g (by simp [h]))
    (fun g h => tG3 g (by simp [h]))
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)
    (fun q h => pW q (hQall.subset h))
    (by
      rw [(hQall.map sqP).countP_eq, List.map_append, List.countP_append, List.countP_map,
        List.countP_map]
      have z : (L1 ++ (L2 ++ (L3 ++ L'))).countP ((fun x => decide (10 < x)) ∘ sqP) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        simp [(pLad q hq).2]
      have s := hsubW.countP_le ((fun x => decide (10 < x)) ∘ sqP)
      have zF : F'.countP ((fun x => decide (10 < x)) ∘ sqP) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        simp [(pF q hq).2.2.1]
      have hRf : Rest.countP ((fun x => decide (10 < x)) ∘ sqP) ≤ 1 := by
        rw [List.countP_eq_length_filter]; exact hR1
      simp only [List.countP_append] at s z ⊢
      omega)
    (by
      have : (L1.map sqP).count 1 = 11 := by
        rw [← lL1, ← List.length_map (f := sqP)]
        exact List.count_eq_length.2 (fun b hb => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb; exact ((pLad q (by simp [hq])).2).symm)
      rw [List.map_append, List.count_append]; omega)
    (by
      have : (L2.map sqP).count 1 = 11 := by
        rw [← lL2, ← List.length_map (f := sqP)]
        exact List.count_eq_length.2 (fun b hb => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb; exact ((pLad q (by simp [hq])).2).symm)
      rw [List.map_append, List.count_append]; omega)
    (by
      have : (L3.map sqP).count 1 = 11 := by
        rw [← lL3, ← List.length_map (f := sqP)]
        exact List.count_eq_length.2 (fun b hb => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb; exact ((pLad q (by simp [hq])).2).symm)
      rw [List.map_append, List.count_append]; omega)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)
    ⟨Cl, (QL ++ flatP QPs).map sqQ, hCc, by rw [hCp.sum_eq]; simp, by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have := (pU q (mW q hq)).2.2.2
      rw [hCp.sum_eq, List.sum_cons]; omega, by
      refine ((hQall.map sqQ).cons 1).trans ?_
      rw [List.map_append, ← List.cons_append]
      exact hCp.symm.append_right _⟩
    hTX
    (by
      have hn : 310 ≤ 1 + (List.map sqQ (L1 ++ O1 ++ (L2 ++ O2) ++ (L3 ++ O3))).sum := by
        rw [(hQall.map sqQ).sum_eq, List.map_append, List.sum_append]; omega
      show (310 : ℤ) ≤ _
      exact_mod_cast hn)
    (by show (c₁ : ℤ) ≤ _; simp only [List.length_append]; push_cast; omega)
    (by show (c₂ : ℤ) ≤ _; simp only [List.length_append]; push_cast; omega)
    (by show (c₃ : ℤ) ≤ _; simp only [List.length_append]; push_cast; omega)
  refine ⟨gsA ++ gsC, ?_, ?_, ?_⟩
  · intro g hg'
    rcases List.mem_append.1 hg' with h | h
    exacts [okA g h, okC g h]
  · rw [List.map_append, List.sum_append, sumA, sumC, add_zero]
  · have q0 : pmS ((s1, bx) :: (List.zipWith sgf e (Gl ++ [s2])).zip FX) =
        pmS ((s1, bx) :: (Gl ++ [s2]).zip FX) := by
      rw [pmS_cons, pmS_cons, pmS_sgf, List.take_of_length_le (by simp; omega)]
    rw [List.flatMap_append, ← Multiset.coe_eq_coe, ← Multiset.coe_add, eA, q0,
      Multiset.coe_eq_coe.2 permC, ← Multiset.coe_add, gm_pairs, sm_pairs]
    change _ = gmS _ + smS _
    have q1 := pmS_zip (Gl ++ [s2]) FX (by simp; omega)
    have q2 := smS_perm hUperm
    have q3 := congrArg smS hO
    have q4 := congrArg smS hO'
    simp only [pmS_cons, pmS_nil, gmS_append, gmS_cons, gmS_nil, smS_append, smS_cons,
      flatP_append, add_zero] at eG q1 q2 q3 q4 ⊢
    rw [eG]
    refine Multiset.ext.2 fun a => ?_
    have c1 := congrArg (Multiset.count a) q1
    have c2 := congrArg (Multiset.count a) q2
    have c3 := congrArg (Multiset.count a) q3
    have c4 := congrArg (Multiset.count a) q4
    simp only [Multiset.count_add] at c1 c2 c3 c4 ⊢
    omega


/-- **`ZSpecW` with the greedy bound in `(e2, d5, d7)`: `(c₁, c₂, c₃) = (44, 43, 44)`.** -/
theorem zSpecW_greedy3 : ZSpecW twinlessNB 44 43 44 :=
  zSpecW_of_tsig 44 43 44 (by norm_num) (by exact_mod_cast tsig3)

/-- **`ZSpecW` with the greedy bound in `(d5, d7)`: `(c₁, c₂, c₃) = (221, 25, 26)`.** -/
theorem zSpecW_greedy2 : ZSpecW twinlessNB 221 25 26 :=
  zSpecW_of_tsig 221 25 26 (by norm_num) (by exact_mod_cast tsig2)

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
#print axioms PowerProducts.W0.tsig3
#print axioms PowerProducts.W0.tsig2
#print axioms PowerProducts.W0.pmS_sgf
#print axioms PowerProducts.W0.sum_dX_sgf
#print axioms PowerProducts.W0.zSpecW_greedy3
#print axioms PowerProducts.W0.zSpecW_greedy2
