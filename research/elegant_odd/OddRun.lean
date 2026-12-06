import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

/-!
# The odd-column run of the binary design (research/elegant_odd, scratch, not in the library)

Notation (see `notes.md`). Exponent pools for the columns with `L ≥ 4` (N = 2n):
* `O  = {e odd, N/2 < e ≤ N}`,
* `V' = {e ≡ 2, 14 (mod 16), N/2 < e ≤ N}` (the pairs `{16m - 2, 16m + 2}`).

Families (always `y = x + 8m`):
* `A5 x m = {y, y+4 | x, x+2, 16m+2}`, `B5 x m = {y+2, y+6 | x+4, x+6, 16m-2}`;
* `A7 x m z = {y, y+2, z+2 | x, x+2, z, 16m+2}`, `B7 x m z = {y+4, y+6, z+4 | x+4, x+6, z+6, 16m-2}`.

The run: step `j` has `x = x₀ + 8j`, `m = m₀ - 2j` (so `y = y₀ - 8j`). `run5 x₀ m₀ J` is `J`
D5-steps, `run7 x₀ m₀ z₀ J` is `J` D7-steps with free quads `z = z₀ + 8j`, and
`oddRun x₀ m₀ J₅ J₇` is `J₇` D7-steps followed by `J₅` D5-steps; the z-quads of the D7-steps
directly follow the whole x-run.

Main results:
* `oddRun_balanced`: `2J₇` balanced 7-groups and `2J₅` balanced 5-groups;
* `mem_oddRun`: an element is used iff it is an odd number of `[x₀, x₀ + 8(J₅ + 2J₇))` or of
  `[y₀ - 8(J-1), y₀ + 6]`, or `≡ 16m₀ ± 2 (mod 32)` in `[16m₀ - 32J + 30, 16m₀ + 2]`
  (`J = J₅ + J₇`, `y₀ = x₀ + 8m₀`);
* `oddRun_nodup`: no element is used twice;
* `oddRun_pool`: under the parameter inequalities every element lies in `O ∪ V'`;
* `oddRun_explicit_all`: for `x₀ = (least odd > N/2) + 8`, `m₀ = ⌊(N - 14 - x₀)/8⌋` all of this
  holds as soon as `64 (J₅ + J₇) + 64 < N`;
* `A5_defect`, `B5_defect` (2-adic defect 0 on positions 0..4), `A7_defect`, `B7_defect`
  (defect `z + y - 3x + 2` on positions 0..6), `oddRun_defect7` (in the run: `|defect| ≤ 16J + 40`).
-/

namespace PowerProducts.ElegantOdd

/-- A signed group of exponents: the plus side and the minus side. -/
structure SGroup where
  plus : List ℕ
  minus : List ℕ

/-- All exponents of a group. -/
def SGroup.elems (g : SGroup) : List ℕ := g.plus ++ g.minus

/-- Zero signed sum. -/
def SGroup.Balanced (g : SGroup) : Prop := g.plus.sum = g.minus.sum

/-! ## The four groups -/

def A5 (x m : ℕ) : SGroup := ⟨[x + 8*m, x + 8*m + 4], [x, x + 2, 16*m + 2]⟩
def B5 (x m : ℕ) : SGroup := ⟨[x + 8*m + 2, x + 8*m + 6], [x + 4, x + 6, 16*m - 2]⟩
def A7 (x m z : ℕ) : SGroup := ⟨[x + 8*m, x + 8*m + 2, z + 2], [x, x + 2, z, 16*m + 2]⟩
def B7 (x m z : ℕ) : SGroup :=
  ⟨[x + 8*m + 4, x + 8*m + 6, z + 4], [x + 4, x + 6, z + 6, 16*m - 2]⟩

theorem A5_balanced (x m : ℕ) : (A5 x m).Balanced := by
  simp [A5, SGroup.Balanced]; omega

theorem B5_balanced (x m : ℕ) (hm : 1 ≤ m) : (B5 x m).Balanced := by
  simp [B5, SGroup.Balanced]; omega

theorem A7_balanced (x m z : ℕ) : (A7 x m z).Balanced := by
  simp [A7, SGroup.Balanced]; omega

theorem B7_balanced (x m z : ℕ) (hm : 1 ≤ m) : (B7 x m z).Balanced := by
  simp [B7, SGroup.Balanced]; omega

/-! ## 2-adic defect of a placement

A group placed on positions `p₁, …, p_s` of a column (cells `k·2^p`) contributes
`Σ pᵢ sᵢ` to the global 2-adic balance (D), `sᵢ` the signed exponents (plus first, then minus).
Since the group sums to zero, shifting all positions by a constant does not change it. -/

/-- signed exponents: plus side positive, minus side negative -/
def SGroup.signed (g : SGroup) : List ℤ := g.plus.map (fun e => (e : ℤ)) ++ g.minus.map (fun e => -(e : ℤ))

/-- the 2-adic defect of `g` placed on the positions `pos` -/
def defect (pos : List ℕ) (g : SGroup) : ℤ :=
  (List.zipWith (fun p v => (p : ℤ) * v) pos g.signed).sum

/-- `A5` on positions `y ↦ 1, y+4 ↦ 3, x ↦ 0, x+2 ↦ 4, 16m+2 ↦ 2`: defect `0`. -/
theorem A5_defect (x m : ℕ) : defect [1, 3, 0, 4, 2] (A5 x m) = 0 := by
  simp [defect, SGroup.signed, A5]; ring

/-- `B5` on the same positions: defect `0`. -/
theorem B5_defect (x m : ℕ) (hm : 1 ≤ m) : defect [1, 3, 0, 4, 2] (B5 x m) = 0 := by
  have : ((16*m - 2 : ℕ) : ℤ) = 16*(m : ℤ) - 2 := by omega
  simp [defect, SGroup.signed, B5, this]; ring

/-- `A7` on positions `(0,5,4,1,6,3,2)`: defect `z + y - 3x + 2` (`y = x + 8m`). -/
theorem A7_defect (x m z : ℕ) :
    defect [0, 5, 4, 1, 6, 3, 2] (A7 x m z) = (z : ℤ) + (x + 8*m) - 3*x + 2 := by
  simp [defect, SGroup.signed, A7]; ring

/-- `B7` on positions `(0,5,4,6,1,3,2)`: defect `z + y - 3x + 2`. -/
theorem B7_defect (x m z : ℕ) (hm : 1 ≤ m) :
    defect [0, 5, 4, 6, 1, 3, 2] (B7 x m z) = (z : ℤ) + (x + 8*m) - 3*x + 2 := by
  have : ((16*m - 2 : ℕ) : ℤ) = 16*(m : ℤ) - 2 := by omega
  simp [defect, SGroup.signed, B7, this]; ring

/-! ## Runs -/

/-- `J` D5-steps starting at `(x₀, m₀)`. -/
def run5 (x₀ m₀ : ℕ) : ℕ → List SGroup
  | 0 => []
  | J + 1 => run5 x₀ m₀ J ++ [A5 (x₀ + 8*J) (m₀ - 2*J), B5 (x₀ + 8*J) (m₀ - 2*J)]

/-- `J` D7-steps starting at `(x₀, m₀)`, free quads at `z₀ + 8j`. -/
def run7 (x₀ m₀ z₀ : ℕ) : ℕ → List SGroup
  | 0 => []
  | J + 1 => run7 x₀ m₀ z₀ J ++
      [A7 (x₀ + 8*J) (m₀ - 2*J) (z₀ + 8*J), B7 (x₀ + 8*J) (m₀ - 2*J) (z₀ + 8*J)]

/-- The whole odd run: `J₇` D7-steps, then `J₅` D5-steps; the z-quads follow the x-run. -/
def oddRun (x₀ m₀ J₅ J₇ : ℕ) : List SGroup :=
  run7 x₀ m₀ (x₀ + 8*(J₅ + J₇)) J₇ ++ run5 (x₀ + 8*J₇) (m₀ - 2*J₇) J₅

/-- All exponents used by a list of groups. -/
def used (G : List SGroup) : List ℕ := G.flatMap SGroup.elems

/-! ## Regions -/

/-- odd numbers in `[a, a + 8J)` (for odd `a`) -/
def InX (a J e : ℕ) : Prop := e % 2 = 1 ∧ a ≤ e ∧ e < a + 8*J

/-- odd numbers in `[y₀ - 8(J-1), y₀ + 6]` -/
def InY (y₀ J e : ℕ) : Prop := e % 2 = 1 ∧ y₀ + 8 ≤ e + 8*J ∧ e ≤ y₀ + 6

/-- `16(m₀ - 2j) ± 2` for `j < J` -/
def InV (m₀ J e : ℕ) : Prop :=
  (e % 32 = (16*m₀ + 2) % 32 ∨ (e + 2) % 32 = (16*m₀) % 32) ∧
    16*m₀ + 30 ≤ e + 32*J ∧ e ≤ 16*m₀ + 2

/-! ## Membership -/

theorem InX_succ (a J e : ℕ) (ha : a % 2 = 1) :
    InX a (J + 1) e ↔ InX a J e ∨
      (e = a + 8*J ∨ e = a + 8*J + 2 ∨ e = a + 8*J + 4 ∨ e = a + 8*J + 6) := by
  simp only [InX]; omega

theorem InY_succ (y₀ J c e : ℕ) (hy : y₀ % 2 = 1) (hc : c + 8*J = y₀) :
    InY y₀ (J + 1) e ↔ InY y₀ J e ∨ (e = c ∨ e = c + 2 ∨ e = c + 4 ∨ e = c + 6) := by
  simp only [InY]; omega

theorem InV_succ (m₀ J m e : ℕ) (hm : m + 2*J = m₀) (h1 : 1 ≤ m) :
    InV m₀ (J + 1) e ↔ InV m₀ J e ∨ (e = 16*m + 2 ∨ e = 16*m - 2) := by
  simp only [InV]; omega

theorem step5_mem (x m e : ℕ) : e ∈ (A5 x m).elems ++ (B5 x m).elems ↔
    (e = x ∨ e = x + 2 ∨ e = x + 4 ∨ e = x + 6) ∨
    (e = x + 8*m ∨ e = x + 8*m + 2 ∨ e = x + 8*m + 4 ∨ e = x + 8*m + 6) ∨
    (e = 16*m + 2 ∨ e = 16*m - 2) := by
  simp only [SGroup.elems, A5, B5, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
  tauto

theorem step7_mem (x m z e : ℕ) : e ∈ (A7 x m z).elems ++ (B7 x m z).elems ↔
    (e = x ∨ e = x + 2 ∨ e = x + 4 ∨ e = x + 6) ∨
    (e = z ∨ e = z + 2 ∨ e = z + 4 ∨ e = z + 6) ∨
    (e = x + 8*m ∨ e = x + 8*m + 2 ∨ e = x + 8*m + 4 ∨ e = x + 8*m + 6) ∨
    (e = 16*m + 2 ∨ e = 16*m - 2) := by
  simp only [SGroup.elems, A7, B7, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
  tauto

theorem used_run5_succ (x₀ m₀ J : ℕ) : used (run5 x₀ m₀ (J + 1)) = used (run5 x₀ m₀ J) ++
    ((A5 (x₀ + 8*J) (m₀ - 2*J)).elems ++ (B5 (x₀ + 8*J) (m₀ - 2*J)).elems) := by
  simp [run5, used]

theorem used_run7_succ (x₀ m₀ z₀ J : ℕ) : used (run7 x₀ m₀ z₀ (J + 1)) =
    used (run7 x₀ m₀ z₀ J) ++ ((A7 (x₀ + 8*J) (m₀ - 2*J) (z₀ + 8*J)).elems ++
      (B7 (x₀ + 8*J) (m₀ - 2*J) (z₀ + 8*J)).elems) := by
  simp [run7, used]

theorem mem_run5 (x₀ m₀ : ℕ) (hx : x₀ % 2 = 1) (J : ℕ) (hJ : 2*J ≤ m₀ + 1) (e : ℕ) :
    e ∈ used (run5 x₀ m₀ J) ↔ (InX x₀ J e ∨ InY (x₀ + 8*m₀) J e ∨ InV m₀ J e) := by
  induction J with
  | zero => simp [run5, used, InX, InY, InV]; omega
  | succ J ih =>
      rw [used_run5_succ, List.mem_append, ih (by omega), step5_mem, InX_succ x₀ J e hx,
        InY_succ (x₀ + 8*m₀) J (x₀ + 8*J + 8*(m₀ - 2*J)) e (by omega) (by omega),
        InV_succ m₀ J (m₀ - 2*J) e (by omega) (by omega)]
      tauto

theorem mem_run7 (x₀ m₀ z₀ : ℕ) (hx : x₀ % 2 = 1) (hz : z₀ % 2 = 1) (J : ℕ)
    (hJ : 2*J ≤ m₀ + 1) (e : ℕ) :
    e ∈ used (run7 x₀ m₀ z₀ J) ↔
      (InX x₀ J e ∨ InX z₀ J e ∨ InY (x₀ + 8*m₀) J e ∨ InV m₀ J e) := by
  induction J with
  | zero => simp [run7, used, InX, InY, InV]; omega
  | succ J ih =>
      rw [used_run7_succ, List.mem_append, ih (by omega), step7_mem, InX_succ x₀ J e hx,
        InX_succ z₀ J e hz,
        InY_succ (x₀ + 8*m₀) J (x₀ + 8*J + 8*(m₀ - 2*J)) e (by omega) (by omega),
        InV_succ m₀ J (m₀ - 2*J) e (by omega) (by omega)]
      tauto

theorem used_oddRun (x₀ m₀ J₅ J₇ : ℕ) : used (oddRun x₀ m₀ J₅ J₇) =
    used (run7 x₀ m₀ (x₀ + 8*(J₅ + J₇)) J₇) ++ used (run5 (x₀ + 8*J₇) (m₀ - 2*J₇) J₅) := by
  simp [oddRun, used]

/-- **Coverage.** The odd run uses exactly the odd numbers of `[x₀, x₀ + 8(J₅ + 2J₇))` and of
`[y₀ - 8(J-1), y₀ + 6]` and the pairs `16(m₀ - 2j) ± 2`, `j < J = J₅ + J₇`. -/
theorem mem_oddRun (x₀ m₀ J₅ J₇ : ℕ) (hx : x₀ % 2 = 1) (hJ : 2*(J₅ + J₇) ≤ m₀ + 1) (e : ℕ) :
    e ∈ used (oddRun x₀ m₀ J₅ J₇) ↔
      (InX x₀ (J₅ + 2*J₇) e ∨ InY (x₀ + 8*m₀) (J₅ + J₇) e ∨ InV m₀ (J₅ + J₇) e) := by
  rw [used_oddRun, List.mem_append,
    mem_run7 x₀ m₀ (x₀ + 8*(J₅ + J₇)) hx (by omega) J₇ (by omega) e,
    mem_run5 (x₀ + 8*J₇) (m₀ - 2*J₇) (by omega) J₅ (by omega) e]
  have hX : (InX x₀ J₇ e ∨ InX (x₀ + 8*(J₅ + J₇)) J₇ e ∨ InX (x₀ + 8*J₇) J₅ e) ↔
      InX x₀ (J₅ + 2*J₇) e := by
    simp only [InX]; omega
  have hY : (InY (x₀ + 8*m₀) J₇ e ∨ InY (x₀ + 8*J₇ + 8*(m₀ - 2*J₇)) J₅ e) ↔
      InY (x₀ + 8*m₀) (J₅ + J₇) e := by
    simp only [InY]; omega
  have hV : (InV m₀ J₇ e ∨ InV (m₀ - 2*J₇) J₅ e) ↔ InV m₀ (J₅ + J₇) e := by
    simp only [InV]; omega
  rw [← hX, ← hY, ← hV]
  tauto

/-! ## No element twice -/

theorem nodup_run5 (x₀ m₀ : ℕ) (hx : x₀ % 2 = 1) (J : ℕ) (hJ : 2*J ≤ m₀ + 1) :
    (used (run5 x₀ m₀ J)).Nodup := by
  induction J with
  | zero => simp [run5, used]
  | succ J ih =>
      rw [used_run5_succ, List.nodup_append]
      refine ⟨ih (by omega), ?_, ?_⟩
      · simp only [SGroup.elems, A5, B5, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, and_true,
          not_false_eq_true]
        omega
      · intro a ha b hb hab
        subst hab
        rw [mem_run5 x₀ m₀ hx J (by omega)] at ha
        rw [step5_mem] at hb
        simp only [InX, InY, InV] at ha
        omega

theorem nodup_run7 (x₀ m₀ z₀ : ℕ) (hx : x₀ % 2 = 1) (hz : z₀ % 2 = 1) (J : ℕ)
    (hJ : 2*J ≤ m₀ + 1) (hxz : z₀ + 8*J ≤ x₀ ∨ x₀ + 8*J ≤ z₀)
    (hzy : z₀ + 8*J + 8*J ≤ x₀ + 8*m₀ + 8) : (used (run7 x₀ m₀ z₀ J)).Nodup := by
  induction J with
  | zero => simp [run7, used]
  | succ J ih =>
      rw [used_run7_succ, List.nodup_append]
      refine ⟨ih (by omega) (by omega) (by omega), ?_, ?_⟩
      · simp only [SGroup.elems, A7, B7, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, and_true,
          not_false_eq_true]
        omega
      · intro a ha b hb hab
        subst hab
        rw [mem_run7 x₀ m₀ z₀ hx hz J (by omega)] at ha
        rw [step7_mem] at hb
        simp only [InX, InY, InV] at ha
        omega

/-- **Disjointness.** Under `2J + J₇ ≤ m₀ + 1` (the x- and z-run end below the y-run) the odd run
uses no element twice. -/
theorem oddRun_nodup (x₀ m₀ J₅ J₇ : ℕ) (hx : x₀ % 2 = 1)
    (hJ : 2*(J₅ + J₇) + J₇ ≤ m₀ + 1) : (used (oddRun x₀ m₀ J₅ J₇)).Nodup := by
  rw [used_oddRun, List.nodup_append]
  refine ⟨nodup_run7 x₀ m₀ (x₀ + 8*(J₅ + J₇)) hx (by omega) J₇ (by omega) (by omega) (by omega),
    nodup_run5 (x₀ + 8*J₇) (m₀ - 2*J₇) (by omega) J₅ (by omega), ?_⟩
  intro a ha b hb hab
  subst hab
  rw [mem_run7 x₀ m₀ (x₀ + 8*(J₅ + J₇)) hx (by omega) J₇ (by omega)] at ha
  rw [mem_run5 (x₀ + 8*J₇) (m₀ - 2*J₇) (by omega) J₅ (by omega)] at hb
  simp only [InX, InY, InV] at ha hb
  omega

/-! ## Zero sums and sizes -/

theorem run5_balanced (x₀ m₀ : ℕ) :
    ∀ J, 2*J ≤ m₀ + 1 → ∀ g ∈ run5 x₀ m₀ J, g.Balanced ∧ g.elems.length = 5
  | 0, _ => by simp [run5]
  | J + 1, hJ => by
      intro g hg
      simp only [run5, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with hg | rfl | rfl
      · exact run5_balanced x₀ m₀ J (by omega) g hg
      · exact ⟨A5_balanced _ _, by simp [A5, SGroup.elems]⟩
      · exact ⟨B5_balanced _ _ (by omega), by simp [B5, SGroup.elems]⟩

theorem run7_balanced (x₀ m₀ z₀ : ℕ) :
    ∀ J, 2*J ≤ m₀ + 1 → ∀ g ∈ run7 x₀ m₀ z₀ J, g.Balanced ∧ g.elems.length = 7
  | 0, _ => by simp [run7]
  | J + 1, hJ => by
      intro g hg
      simp only [run7, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with hg | rfl | rfl
      · exact run7_balanced x₀ m₀ z₀ J (by omega) g hg
      · exact ⟨A7_balanced _ _ _, by simp [A7, SGroup.elems]⟩
      · exact ⟨B7_balanced _ _ _ (by omega), by simp [B7, SGroup.elems]⟩

theorem run5_length (x₀ m₀ : ℕ) : ∀ J, (run5 x₀ m₀ J).length = 2*J
  | 0 => rfl
  | J + 1 => by simp [run5, run5_length x₀ m₀ J]; omega

theorem run7_length (x₀ m₀ z₀ : ℕ) : ∀ J, (run7 x₀ m₀ z₀ J).length = 2*J
  | 0 => rfl
  | J + 1 => by simp [run7, run7_length x₀ m₀ z₀ J]; omega

/-- **Zero sums.** The odd run consists of `2J₇` balanced 7-groups followed by `2J₅` balanced
5-groups. -/
theorem oddRun_balanced (x₀ m₀ J₅ J₇ : ℕ) (hJ : 2*(J₅ + J₇) ≤ m₀ + 1) :
    (∀ g ∈ run7 x₀ m₀ (x₀ + 8*(J₅ + J₇)) J₇, g.Balanced ∧ g.elems.length = 7) ∧
    (∀ g ∈ run5 (x₀ + 8*J₇) (m₀ - 2*J₇) J₅, g.Balanced ∧ g.elems.length = 5) ∧
    (run7 x₀ m₀ (x₀ + 8*(J₅ + J₇)) J₇).length = 2*J₇ ∧
    (run5 (x₀ + 8*J₇) (m₀ - 2*J₇) J₅).length = 2*J₅ :=
  ⟨run7_balanced _ _ _ J₇ (by omega), run5_balanced _ _ J₅ (by omega),
    run7_length _ _ _ _, run5_length _ _ _⟩

/-! ## 2-adic defect along the run -/

/-- In the odd run the D7-step `j < J₇` has `x = x₀ + 8j`, `m = m₀ - 2j`, `z = x₀ + 8J + 8j`, so
both of its groups have defect `z + y - 3x + 2 = 8m₀ - x₀ + 8J - 24j + 2` on the placements of
`A7_defect`, `B7_defect`. -/
theorem oddRun_defect7 (x₀ m₀ J₅ J₇ j : ℕ) (hj : j < J₇) (hJ : 2*(J₅ + J₇) ≤ m₀ + 1) :
    defect [0, 5, 4, 1, 6, 3, 2] (A7 (x₀ + 8*j) (m₀ - 2*j) (x₀ + 8*(J₅ + J₇) + 8*j)) =
      8*(m₀ : ℤ) - x₀ + 8*(J₅ + J₇) - 24*j + 2 ∧
    defect [0, 5, 4, 6, 1, 3, 2] (B7 (x₀ + 8*j) (m₀ - 2*j) (x₀ + 8*(J₅ + J₇) + 8*j)) =
      8*(m₀ : ℤ) - x₀ + 8*(J₅ + J₇) - 24*j + 2 := by
  rw [A7_defect, B7_defect _ _ _ (by omega)]
  constructor <;> push_cast <;> omega

/-! ## Inside the pools -/

/-- the pool `O` -/
def InO (N e : ℕ) : Prop := e % 2 = 1 ∧ N < 2*e ∧ e ≤ N

/-- the pool `V'` -/
def InV' (N e : ℕ) : Prop := (e % 16 = 2 ∨ e % 16 = 14) ∧ N < 2*e ∧ e ≤ N

/-- **Pools.** If `x₀ > N/2`, `y₀ + 6 ≤ N` and the lowest pair `16(m₀ - 2(J-1)) ± 2` is
`> N/2`, every used odd element lies in `O` and every used even element in `V'`. -/
theorem oddRun_pool (N x₀ m₀ J₅ J₇ : ℕ) (hx : x₀ % 2 = 1) (hJ : 2*(J₅ + J₇) + J₇ ≤ m₀ + 1)
    (h1 : N < 2*x₀) (h3 : x₀ + 8*m₀ + 6 ≤ N) (h5 : N + 64*(J₅ + J₇) < 32*m₀ + 60) :
    ∀ e ∈ used (oddRun x₀ m₀ J₅ J₇), (e % 2 = 1 ∧ InO N e) ∨ (e % 2 = 0 ∧ InV' N e) := by
  intro e he
  rw [mem_oddRun x₀ m₀ J₅ J₇ hx (by omega)] at he
  simp only [InX, InY, InV, InO, InV'] at he ⊢
  omega

/-! ## Explicit parameters -/

/-- the least odd number `> N/2`, plus 8 -/
def x0of (N : ℕ) : ℕ := if (N / 2) % 2 = 0 then N / 2 + 9 else N / 2 + 10

/-- `m₀ = ⌊(N - 14 - x₀)/8⌋` -/
def m0of (N : ℕ) : ℕ := (N - 14 - x0of N) / 8

/-- The explicit parameters satisfy the hypotheses as soon as `64(J₅ + J₇) + 64 < N`; the four
smallest and the four largest odd numbers of `O` stay unused, and `-42 < 8m₀ - x₀ ≤ -32`. -/
theorem oddRun_explicit (N J₅ J₇ : ℕ) (hN : N % 2 = 0) (hJ : 64*(J₅ + J₇) + 64 < N) :
    (x0of N) % 2 = 1 ∧ 2*(J₅ + J₇) + J₇ ≤ m0of N + 1 ∧ N < 2 * x0of N ∧
      x0of N + 8 * m0of N + 6 ≤ N ∧ N + 64*(J₅ + J₇) < 32 * m0of N + 60 ∧
      N + 16 ≤ 2 * x0of N ∧ x0of N + 8 * m0of N + 14 ≤ N ∧
      x0of N < 8 * m0of N + 42 ∧ 8 * m0of N + 32 ≤ x0of N := by
  unfold m0of x0of
  split_ifs <;> omega

/-- **The odd run, explicit.** For even `N` and `64(J₅ + J₇) + 64 < N`: no element twice, all in
`O ∪ V'`, all groups balanced of size 5 or 7, and each 7-group has a placement with
`|defect| ≤ 16(J₅ + J₇) + 40` (the 5-groups have placements with defect `0`). -/
theorem oddRun_explicit_all (N J₅ J₇ : ℕ) (hN : N % 2 = 0) (hJ : 64*(J₅ + J₇) + 64 < N) :
    (used (oddRun (x0of N) (m0of N) J₅ J₇)).Nodup ∧
    (∀ e ∈ used (oddRun (x0of N) (m0of N) J₅ J₇),
        (e % 2 = 1 ∧ InO N e) ∨ (e % 2 = 0 ∧ InV' N e)) ∧
    (∀ g ∈ oddRun (x0of N) (m0of N) J₅ J₇, g.Balanced ∧
        (g.elems.length = 5 ∨ g.elems.length = 7)) ∧
    (∀ j < J₇,
      (-(16*((J₅ + J₇ : ℕ) : ℤ) + 40) ≤ defect [0, 5, 4, 1, 6, 3, 2]
          (A7 (x0of N + 8*j) (m0of N - 2*j) (x0of N + 8*(J₅ + J₇) + 8*j)) ∧
        defect [0, 5, 4, 1, 6, 3, 2]
          (A7 (x0of N + 8*j) (m0of N - 2*j) (x0of N + 8*(J₅ + J₇) + 8*j)) ≤
          16*((J₅ + J₇ : ℕ) : ℤ) + 40) ∧
      (-(16*((J₅ + J₇ : ℕ) : ℤ) + 40) ≤ defect [0, 5, 4, 6, 1, 3, 2]
          (B7 (x0of N + 8*j) (m0of N - 2*j) (x0of N + 8*(J₅ + J₇) + 8*j)) ∧
        defect [0, 5, 4, 6, 1, 3, 2]
          (B7 (x0of N + 8*j) (m0of N - 2*j) (x0of N + 8*(J₅ + J₇) + 8*j)) ≤
          16*((J₅ + J₇ : ℕ) : ℤ) + 40)) := by
  obtain ⟨hx, hJ', h1, h3, h5, -, -, h8, h9⟩ := oddRun_explicit N J₅ J₇ hN hJ
  refine ⟨oddRun_nodup _ _ _ _ hx hJ', oddRun_pool N _ _ _ _ hx hJ' h1 h3 h5, ?_, ?_⟩
  · intro g hg
    obtain ⟨b7, b5, -, -⟩ := oddRun_balanced (x0of N) (m0of N) J₅ J₇ (by omega)
    simp only [oddRun, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ⟨(b7 g hg).1, Or.inr (b7 g hg).2⟩
    · exact ⟨(b5 g hg).1, Or.inl (b5 g hg).2⟩
  · intro j hj
    obtain ⟨dA, dB⟩ := oddRun_defect7 (x0of N) (m0of N) J₅ J₇ j hj (by omega)
    rw [dA, dB]
    push_cast
    omega

end PowerProducts.ElegantOdd

#print axioms PowerProducts.ElegantOdd.mem_oddRun
#print axioms PowerProducts.ElegantOdd.oddRun_nodup
#print axioms PowerProducts.ElegantOdd.oddRun_pool
#print axioms PowerProducts.ElegantOdd.oddRun_explicit_all
#print axioms PowerProducts.ElegantOdd.A5_defect
#print axioms PowerProducts.ElegantOdd.B5_defect
