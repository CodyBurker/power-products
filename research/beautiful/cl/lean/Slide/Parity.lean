/- STATUS (agent CL, 2026-12-20): UNVERIFIED DRAFT. This file has NOT been kernel-checked: the
   Lean process was killed (exit 137) before finishing. It is superseded by LN's
   `Slide/Parity.lean` on exp/slide-lean (commit 4a379d5, `parity_obl : ParityObl`).
   Kept only as a record; nothing may be cited from it as LEAN. -/
import Slide.Spec

/-!
# Theorem 4 of the slide design: every free run is even (agent CL)

Paper source: `research/beautiful/cl/CLOSURE.md` §4.1–§4.2 (Theorem 4) and `PARITY.md` on
`exp/beauty-cl`. The layout is Agent LA's `Slide/Layout.lean` (`Params`, `params n`), the
obligation is `ParityObl` of `Slide/Spec.lean`. Nothing here knows about tiles or balance.

## What is proved

1. **Counting** (§1). For any `use`, `Σ use ≡ c₁ + 2c₂ + 3c₃ (mod 4)` (`sum_mod_four`), and for the
   slide design `Σ_k use n k + 1 + ε + [n ≡ 6 (8)] = #bases` (`sum_use`: the cell 1, the cell `p`,
   the cell `2^t` are the untiled bases). With LN's `card_bases_mod4` the class counts are forced
   mod 4:

       3m + 2F + 2H + 1 + 2ε ≡ n + ι   (mod 4)          (`counted_params`, `Counted.hcount`)

   in particular `m ≡ n + 1 + ι (mod 2)` (`Counted.m_parity`; CLOSURE.md §4.2 step 5).
2. **The layout equations in additive form** (§2, `eqs : Counted P → Honest P → Eqs P`): every
   truncated subtraction and division of `Slide/Layout.lean` is exact, given the seven
   inequalities `Honest P` (they follow from LA's `Position P`: `honest_of_position`).
3. **Theorem 4** (§3): `c ≡ ε`, `|R1| ≡ ε`, and `|R2|`, `|R3|`, `|R4|`, `|W| − zv` are even
   (`c_parity`, `r1Len_parity`, `r2Len_even`, `r3Len_even`, `r4Len_even`, `wLen_even`; bundled as
   `theorem4`). `chainO`, `chainV`: the blocks of the two chains are adjacent.
4. **The second level** (§4): `|free| ≡ 2F (mod 4)` (`free_mod_four`; this is where the count
   mod 4 is used), hence `quads` (LA's sixth field: `#O-dominoes + #V-dominoes + #hole pairs ≡ F`)
   and, in the vocabulary of LN's `closure_runs`, `Os_even` and `pairs4_parity`.
5. **The obligation** (§5): `parity_obl : ParityObl`, i.e.
   `∀ n, n₀ ≤ n → PackSpec n → PositionSpec n → ParitySpec n`.
6. **The abstract slide-graph lemma** (§6; PARITY.md Theorem P, part A): if every vertex is joined
   to a base vertex by a path of slides and the total defect is even, some set of slides clears
   every parity (`mem_reach_of_connected`); conversely slides never change the total defect
   (`sum_eq_zero_of_mem_reach`). Theorem 4 is the instance "path R1 —(h)— R3 —(t)— R2 with defect
   ε, pendant edges R4 —(θ)— cell 1 —(zv)— W"; it is proved directly in §3, the lemma says why
   two binary choices suffice.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace PowerProducts.Slide.Parity

open PowerProducts PowerProducts.TileFrame

/-! ## 1. Counting: the class counts are forced by the cell count -/

/-- the sum of the usable heights mod 4, from the class counts -/
theorem sum_mod_four (use : ℕ → ℕ) : ∀ ks : List ℕ,
    (ks.map use).sum % 4 =
      (classCount use ks 1 + 2 * classCount use ks 2 + 3 * classCount use ks 3) % 4
  | [] => by simp [classCount]
  | k :: ks => by
      have ih := sum_mod_four use ks
      unfold classCount at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
      split_ifs <;> omega

/-- pointwise `g + d = f` gives `Σ g + Σ d = Σ f` -/
theorem sum_map_add_eq (f g d : ℕ → ℕ) : ∀ ks : List ℕ, (∀ k ∈ ks, g k + d k = f k) →
    (ks.map g).sum + (ks.map d).sum = (ks.map f).sum
  | [], _ => by simp
  | k :: ks, h => by
      have ih := sum_map_add_eq f g d ks fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hk := h k List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      omega

/-- the sum of an indicator -/
theorem sum_indicator (k₀ d : ℕ) : ∀ ks : List ℕ,
    (ks.map fun k => if k = k₀ then d else 0).sum = d * ks.count k₀
  | [] => by simp
  | k :: ks => by
      have ih := sum_indicator k₀ d ks
      simp only [List.map_cons, List.sum_cons, List.count_cons, ih, beq_iff_eq]
      split_ifs <;> ring

/-- `ε = [n ≡ 1 (mod 4)]` -/
def eps (n : ℕ) : ℕ := if n % 4 = 1 then 1 else 0

/-- `[n ≡ 6 (mod 8)]` -/
def six (n : ℕ) : ℕ := if n % 8 = 6 then 1 else 0

/-- `ι = [n ≡ 2 (mod 8)]` -/
def iota (n : ℕ) : ℕ := if n % 8 = 2 then 1 else 0

theorem eps_spec (n : ℕ) : (n % 4 = 1 → eps n = 1) ∧ (n % 4 ≠ 1 → eps n = 0) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem six_spec (n : ℕ) : (n % 8 = 6 → six n = 1) ∧ (n % 8 ≠ 6 → six n = 0) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem iota_spec (n : ℕ) : (n % 8 = 2 → iota n = 1) ∧ (n % 8 ≠ 2 → iota n = 0) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- the untiled cells of a column: column 1 loses the cell 1 (and `2^t` if `n ≡ 6 mod 8`),
column `p` loses the cell `p` if `n ≡ 1 mod 4` -/
theorem use_add (n k : ℕ) (hn : 9 ≤ n) (hk : k ∈ oddCols (2 * n)) :
    use n k + ((if k = 1 then 1 + six n else 0) + (if k = sqp n then eps n else 0)) =
      height (2 * n) k := by
  have h3 := height_ge_three_of_mem hk
  have hp := sqp_spec n (by omega)
  have hp1 : sqp n ≠ 1 := by
    intro h; rw [h] at hp; omega
  unfold use start eps six
  split_ifs <;> omega

/-- **The tiled cells.** All bases are tiled except the cell 1, the cell `p` (`ε = 1`) and the
cell `2^t` (`n ≡ 6 mod 8`). -/
theorem sum_use (n : ℕ) (hn : 9 ≤ n) :
    ((oddCols (2 * n)).map (use n)).sum + (1 + eps n + six n) = (frameBases (2 * n)).length := by
  have hnd : (oddCols (2 * n)).Nodup := List.Nodup.filter _ List.nodup_range'
  have h1 : (1 : ℕ) ∈ oddCols (2 * n) := mem_oddCols.2 ⟨by norm_num, by omega⟩
  have hp := sqp_spec n (by omega)
  have hp3 : 3 ≤ sqp n := by
    have hp1 : sqp n ≠ 1 := by
      intro h; rw [h] at hp; omega
    omega
  have hpp : 3 * sqp n ≤ sqp n * sqp n := Nat.mul_le_mul_right _ hp3
  have hpm : sqp n ∈ oddCols (2 * n) := mem_oddCols.2 ⟨hp.1, by linarith [hp.2.1]⟩
  have key := sum_map_add_eq (height (2 * n)) (use n)
    (fun k => (if k = 1 then 1 + six n else 0) + (if k = sqp n then eps n else 0))
    (oddCols (2 * n)) (fun k hk => use_add n k hn hk)
  rw [List.sum_map_add, sum_indicator, sum_indicator, List.count_eq_one_of_mem hnd h1,
    List.count_eq_one_of_mem hnd hpm] at key
  rw [card_frameBases]
  omega

/-- **The class counts mod 4** of the slide design: `F + 2H + 3T + (untiled cells) ≡ #bases`. -/
theorem count_mod_four (n : ℕ) (hn : 9 ≤ n) :
    ((params n).F + 2 * (params n).H + 3 * ((params n).m - (params n).F) + 1 + eps n + six n) % 4 =
      (frameBases (2 * n)).length % 4 := by
  have h1 := sum_mod_four (use n) (oddCols (2 * n))
  have h2 := sum_use n hn
  show (classCount (use n) (oddCols (2 * n)) 1 + 2 * classCount (use n) (oddCols (2 * n)) 2 +
    3 * (classCount (use n) (oddCols (2 * n)) 1 + classCount (use n) (oddCols (2 * n)) 3 -
      classCount (use n) (oddCols (2 * n)) 1) + 1 + eps n + six n) % 4 = _
  omega

/-! ## 2. The layout in additive form -/

theorem ε_spec (P : Params) : (P.n % 4 = 1 → P.ε = 1) ∧ (P.n % 4 ≠ 1 → P.ε = 0) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem ι_spec (P : Params) : (P.n % 8 = 2 → P.ι = 1) ∧ (P.n % 8 ≠ 2 → P.ι = 0) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem θ_spec (P : Params) :
    (P.n % 8 = 1 ∨ P.n % 8 = 2 ∨ P.n % 8 = 4 ∨ P.n % 8 = 7 → P.θ = 1) ∧
    (¬(P.n % 8 = 1 ∨ P.n % 8 = 2 ∨ P.n % 8 = 4 ∨ P.n % 8 = 7) → P.θ = 0) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem zv_spec (P : Params) :
    (P.n % 8 = 0 ∨ P.n % 8 = 3 ∨ P.n % 8 = 5 → P.zv = 1) ∧
    (¬(P.n % 8 = 0 ∨ P.n % 8 = 3 ∨ P.n % 8 = 5) → P.zv = 0) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem t6_spec (P : Params) :
    ((2 * P.a + 1 + 3 * P.σ) % 4 = 0 → P.t6 = 0) ∧ ((2 * P.a + 1 + 3 * P.σ) % 4 ≠ 0 → P.t6 = 1) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- the residue flags of `P`, in `omega`-usable form -/
local macro "cl_flags " P:term : tactic => `(tactic| (
  have := ε_spec $P; have := ι_spec $P; have := θ_spec $P; have := zv_spec $P))

/-- **What the parity theorem needs to know about the counts** `m`, `F`, `H`: the chain ends are
those of the board `1..2n`, and the class counts satisfy the congruence forced by the cell count.
`counted_params` proves it for `params n`. -/
structure Counted (P : Params) : Prop where
  hσ : P.σ = sigma (2 * P.n)
  hτ : P.τ = tau (2 * P.n)
  hF : P.F ≤ P.m
  hcount : (3 * P.m + 2 * P.F + 2 * P.H + 1 + 2 * P.ε) % 4 = (P.n + P.ι) % 4

/-- **The counts of the board are forced** (`n ≥ 9`): `3m + 2F + 2H + 1 + 2ε ≡ n + ι (mod 4)`. -/
theorem counted_params (n : ℕ) (hn : 9 ≤ n) : Counted (params n) := by
  refine ⟨rfl, rfl, Nat.le_add_right _ _, ?_⟩
  have h := count_mod_four n hn
  have hb := card_bases_mod4 n
  have e1 : (params n).ε = eps n := rfl
  have e2 : (params n).ι = iota n := rfl
  have e3 : (params n).n = n := rfl
  have := eps_spec n
  have := six_spec n
  have := iota_spec n
  have hF : (params n).F ≤ (params n).m := Nat.le_add_right _ _
  rw [e1, e2, e3]
  omega

/-- **The parity of `m`** (CLOSURE.md §4.2, step 5): `m ≡ n + 1 + ι (mod 2)`. -/
theorem Counted.m_parity {P : Params} (hC : Counted P) : P.m % 2 = (P.n + 1 + P.ι) % 2 := by
  have := hC.hcount
  omega

/-- **Honest subtractions**: the seven inequalities under which the truncated subtractions of
`Slide/Layout.lean` are exact (a part of the position obligations, CLOSURE.md §4.4). -/
structure Honest (P : Params) : Prop where
  hn : 9 ≤ P.n
  /-- `c` is honest -/
  hc : P.m + P.ε + P.h + P.ι ≤ P.S
  /-- `a` is honest -/
  ha : P.ι + P.c ≤ P.m
  /-- `|R2| ≥ 0` -/
  hr2 : P.r2Start ≤ P.y0
  /-- `|R3| ≥ 0` -/
  hr3 : P.r3Start ≤ P.bLow
  /-- `|R4| ≥ 0` -/
  hr4 : P.r4Start + 2 * P.θ ≤ 2 * P.n + 1
  /-- `|W| − zv ≥ 0` -/
  hw : 2 * P.H + P.zv ≤ P.c + P.h + P.ι

/-- **The layout equations**, without truncated subtraction or division. -/
structure Eqs (P : Params) : Prop where
  σodd : P.σ % 2 = 1
  τodd : P.τ % 2 = 1
  σn : P.σ = 2 * ((P.n / 2 + 1) / 2) + 1
  τn : P.τ + (P.n + 1) % 2 = P.n
  eS : P.σ + 2 * P.S = P.τ + 2
  h1 : P.h ≤ 1
  eh : (P.h + P.S + P.m + P.ι) % 2 = 0
  ec : P.c + P.m + P.ε + P.h + P.ι = P.S
  ea : P.a + P.ι + P.c = P.m
  ex0 : P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε
  eb : P.bLow + 2 = 3 * P.σ + 2 * P.a
  t1 : P.t6 ≤ 1
  ey0 : P.y0 + 1 + 2 * P.t6 = P.x0
  /-- slide (t): the six block starts at `y0 ≡ bLow (mod 4)` -/
  et : P.y0 % 4 = P.bLow % 4
  ecS : P.cS0 = P.σ + 2 * P.a + 2 * P.ε
  ecB : P.cB0 = P.τ + 2 + 2 * P.h
  er1s : P.r1Start = P.cS0 + 2 * P.c
  er1 : P.r1Len = P.c + 2 * P.h + 2 * P.ι
  er2s : P.r2Start = P.cB0 + 2 * P.c
  er2 : P.r2Start + 2 * P.r2Len = P.y0
  er3s : P.r3Start = P.y0 + 8 * P.H
  er3 : P.r3Start + 2 * P.r3Len = P.bLow
  er4s : P.r4Start = 3 * P.σ + 4 * P.a + 2
  er4 : P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1
  ews : P.wStart = P.x0 + 8 * P.H
  ew : P.wLen + 2 * P.H + P.zv = P.c + P.h + P.ι

variable {P : Params}

theorem eqs (hC : Counted P) (hH : Honest P) : Eqs P := by
  obtain ⟨hn, hc, ha, hr2, hr3, hr4, hw⟩ := hH
  have hσ : P.σ = 2 * ((2 * P.n / 4 + 1) / 2) + 1 := hC.hσ
  have hτ : P.τ = 2 * ((2 * P.n / 2 + 1) / 2) - 1 := hC.hτ
  have dS : P.S = (P.τ - P.σ) / 2 + 1 := rfl
  have dh : P.h = (P.S + P.m + P.ι) % 2 := rfl
  have dc : P.c = P.S - (P.m + P.ε + P.h + P.ι) := rfl
  have da : P.a = P.m - P.ι - P.c := rfl
  have dx : P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε := rfl
  have db : P.bLow = 3 * P.σ + 2 * P.a - 2 := rfl
  have dy : P.y0 = P.x0 - 1 - 2 * P.t6 := rfl
  have dt := t6_spec P
  have dcS : P.cS0 = P.σ + 2 * P.a + 2 * P.ε := rfl
  have dcB : P.cB0 = P.τ + 2 + 2 * P.h := rfl
  have d1s : P.r1Start = P.cS0 + 2 * P.c := rfl
  have d1 : P.r1Len = P.c + 2 * P.h + 2 * P.ι := rfl
  have d2s : P.r2Start = P.cB0 + 2 * P.c := rfl
  have d2 : P.r2Len = (P.y0 - P.r2Start) / 2 := rfl
  have d3s : P.r3Start = P.y0 + 8 * P.H := rfl
  have d3 : P.r3Len = (P.bLow - P.r3Start) / 2 := rfl
  have d4s : P.r4Start = 3 * P.σ + 4 * P.a + 2 := rfl
  have d4 : P.r4Len = (2 * P.n + 1 - 2 * P.θ - P.r4Start) / 2 := rfl
  have dws : P.wStart = P.x0 + 8 * P.H := rfl
  have dw : P.wLen = P.c + P.h + P.ι - 2 * P.H - P.zv := rfl
  have σodd : P.σ % 2 = 1 := by omega
  have τodd : P.τ % 2 = 1 := by omega
  have t1 : P.t6 ≤ 1 := by omega
  have ey0 : P.y0 + 1 + 2 * P.t6 = P.x0 := by omega
  have eb : P.bLow + 2 = 3 * P.σ + 2 * P.a := by omega
  exact
    { σodd := σodd
      τodd := τodd
      σn := by omega
      τn := by omega
      eS := by omega
      h1 := by omega
      eh := by omega
      ec := by omega
      ea := by omega
      ex0 := dx
      eb := eb
      t1 := t1
      ey0 := ey0
      et := by omega
      ecS := dcS
      ecB := dcB
      er1s := d1s
      er1 := d1
      er2s := d2s
      er2 := by omega
      er3s := d3s
      er3 := by omega
      er4s := d4s
      er4 := by omega
      ews := dws
      ew := by omega }

/-! ## 3. Theorem 4: the parities of the free runs -/

/-- slide (h): `c ≡ ε (mod 2)` -/
theorem c_parity (E : Eqs P) : P.c % 2 = P.ε := by
  have := E.eh
  have := E.ec
  cl_flags P
  omega

/-- **Theorem 4.1**: `|R1| ≡ ε` (odd exactly when the square sits in it) -/
theorem r1Len_parity (E : Eqs P) : P.r1Len % 2 = P.ε := by
  have := c_parity E
  have := E.er1
  omega

/-- **Theorem 4.2**: `|R3|` is even (slide (t)) -/
theorem r3Len_even (E : Eqs P) : P.r3Len % 2 = 0 := by
  have := E.et
  have := E.er3
  have := E.er3s
  omega

/-- `|R2| + |R3| ≡ c + ε`: independent of every count (CLOSURE.md §4.2, step 3) -/
theorem r2r3_sum (E : Eqs P) : (P.r2Len + P.r3Len) % 2 = (P.c + P.ε) % 2 := by
  obtain ⟨σodd, τodd, σn, τn, eS, h1, eh, ec, ea, ex0, eb, t1, ey0, et, ecS, ecB, er1s, er1,
    er2s, er2, er3s, er3, er4s, er4, ews, ew⟩ := E
  omega

/-- **Theorem 4.3**: `|R2|` is even -/
theorem r2Len_even (E : Eqs P) : P.r2Len % 2 = 0 := by
  have := r2r3_sum E
  have := r3Len_even E
  have := c_parity E
  omega

/-- **Theorem 4.4**: `|R4|` is even (slide (top): `θ = 1` exactly when the O chain is odd) -/
theorem r4Len_even (E : Eqs P) : P.r4Len % 2 = 0 := by
  have := E.σn
  have := E.er4
  have := E.er4s
  cl_flags P
  omega

/-- **Theorem 4.5**: `|W| − zv` is even (the parity of `m` is forced by the cell count) -/
theorem wLen_even (hC : Counted P) (E : Eqs P) : P.wLen % 2 = 0 := by
  have := hC.m_parity
  have := E.σn
  have := E.τn
  have := E.eS
  have := E.ec
  have := E.ew
  cl_flags P
  omega

/-- **Theorem 4** (CLOSURE.md §4.2): `c ≡ ε`, `|R1| ≡ ε`, and `|R2|`, `|R3|`, `|R4|`, `|W| − zv`
are even. -/
theorem theorem4 (hC : Counted P) (hH : Honest P) :
    P.c % 2 = P.ε ∧ P.r1Len % 2 = P.ε ∧ P.r2Len % 2 = 0 ∧ P.r3Len % 2 = 0 ∧ P.r4Len % 2 = 0 ∧
      P.wLen % 2 = 0 :=
  have E := eqs hC hH
  ⟨c_parity E, r1Len_parity E, r2Len_even E, r3Len_even E, r4Len_even E, wLen_even hC E⟩

/-- **The O chain is cut into adjacent blocks**: A-run `s` (and `e`), C-run `s′`, R1, C-run `b′`,
R2, sixes, R3, A-run `b`, domino, fives' `b + 4`, R4 (and the top `N − 1` when `θ = 1`). -/
theorem chainO (E : Eqs P) (hFa : P.F ≤ P.a) :
    P.cS0 = P.σ + 2 * P.a + 2 * P.ε ∧ P.r1Start = P.cS0 + 2 * P.c ∧
    P.r1Start + 2 * P.r1Len = P.cB0 ∧ P.r2Start = P.cB0 + 2 * P.c ∧
    P.r2Start + 2 * P.r2Len = P.y0 ∧ P.r3Start = P.y0 + 2 * (4 * P.H) ∧
    P.r3Start + 2 * P.r3Len = P.bLow ∧ P.domStart = P.bLow + 2 * (P.a - P.F) ∧
    P.domStart + 2 * 2 + 2 * P.F = P.r4Start ∧
    P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1 := by
  obtain ⟨σodd, τodd, σn, τn, eS, h1, eh, ec, ea, ex0, eb, t1, ey0, et, ecS, ecB, er1s, er1,
    er2s, er2, er3s, er3, er4s, er4, ews, ew⟩ := E
  have dd : P.domStart = P.bLow + 2 * (P.a - P.F) := rfl
  refine ⟨ecS, er1s, by omega, er2s, er2, by omega, er3, dd, by omega, er4⟩

/-- **The V chain is cut into adjacent blocks**: A-run `v` (and `2e`), sixes, W (and its top when
`zv = 1`), C-run `v′` (and `N − 2 = 2τ` when `ι = 1`). -/
theorem chainV (E : Eqs P) :
    P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε ∧ P.wStart = P.x0 + 4 * (2 * P.H) ∧
    P.wStart + 4 * (P.wLen + P.zv) = P.cS0 + P.cB0 ∧
    P.cS0 + P.cB0 + 4 * P.c + 4 * P.ι = 2 * P.τ + 4 := by
  obtain ⟨σodd, τodd, σn, τn, eS, h1, eh, ec, ea, ex0, eb, t1, ey0, et, ecS, ecB, er1s, er1,
    er2s, er2, er3s, er3, er4s, er4, ews, ew⟩ := E
  refine ⟨ex0, by omega, by omega, by omega⟩

/-! ## 4. The second level: the pairs for the fives -/

/-- **The free set mod 4.** The number of free exponents is `≡ 2F (mod 4)`: after the `F` pairs
for the fives the rest can be a union of quads. This is the cell count mod 4. -/
theorem free_mod_four (hC : Counted P) (E : Eqs P) :
    (P.r1Len - P.ε + P.r2Len + P.r3Len + 2 + P.r4Len + P.wLen) % 4 = (2 * P.F) % 4 := by
  have hcnt := hC.hcount
  have hr1 := r1Len_parity E
  obtain ⟨σodd, τodd, σn, τn, eS, h1, eh, ec, ea, ex0, eb, t1, ey0, et, ecS, ecB, er1s, er1,
    er2s, er2, er3s, er3, er4s, er4, ews, ew⟩ := E
  cl_flags P
  -- |R2| + |R3| and |R4| in closed form
  have e23 : P.r2Len + P.r3Len + 4 * P.H + P.S + P.h + P.c + 1 = P.σ + P.a := by omega
  have e4 : 2 * P.r4Len + 4 * P.a + 2 * P.θ + 3 * P.σ + 1 = 2 * P.n := by omega
  omega

theorem sum_r1Pieces (P : Params) : (P.r1Pieces.map Prod.snd).sum =
    if P.ε = 1 then P.holeOff / 2 + (P.r1Len - 1 - P.holeOff) / 2 else P.r1Len / 2 := by
  unfold Params.r1Pieces
  split_ifs <;> simp

theorem sum_r3Pieces (P : Params) : (P.r3Pieces.map Prod.snd).sum =
    if P.win = 1 then 1 + (P.r3Len / 2 - 2) else P.r3Len / 2 := by
  unfold Params.r3Pieces
  split_ifs <;> simp

theorem sum_wPieces (P : Params) : (P.wPieces.map Prod.snd).sum =
    if P.win = 1 then P.wLen / 2 - 1 else P.wLen / 2 := by
  unfold Params.wPieces
  split_ifs <;> simp

theorem sum_Os (P : Params) : (P.Os.map Prod.snd).sum =
    (P.r1Pieces.map Prod.snd).sum + P.r2Len / 2 + (P.r3Pieces.map Prod.snd).sum + 1 +
      P.r4Len / 2 := by
  simp only [Params.Os, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem length_holePairs (P : Params) :
    P.holePairs.length = if P.ε = 1 ∧ P.holeOff % 2 = 1 then 1 else 0 := by
  unfold Params.holePairs
  split_ifs <;> rfl

theorem length_pairs4 (P : Params) :
    P.pairs4.length = (P.Vs.map Prod.snd).sum + P.holePairs.length := by
  simp [Params.pairs4, domBottoms, List.length_flatMap]

/-- the hole cuts the odd run R1 into two sides of equal parity; with the hole pair both sides
are unions of dominoes -/
theorem r1_hole_account (P : Params) (hodd : P.r1Len % 2 = 1) (hhole : P.holeOff < P.r1Len) :
    2 * (P.holeOff / 2) + 2 * (P.holeOff % 2) + 1 + 2 * ((P.r1Len - 1 - P.holeOff) / 2) =
      P.r1Len := by
  omega

/-- **The pairs** (LA's `Parity.quads`): `#O-dominoes + #V-dominoes + #hole pairs ≡ F (mod 2)`,
before the window quad. -/
theorem quads (hC : Counted P) (hH : Honest P) (hhole : P.ε = 1 → P.holeOff < P.r1Len) :
    (P.oDom0 + P.wLen / 2 + P.holePairs.length + P.F) % 2 = 0 := by
  have E := eqs hC hH
  obtain ⟨hc, h1, h2, h3, h4, hw⟩ := theorem4 hC hH
  have hfree := free_mod_four hC E
  have hr1 := sum_r1Pieces P
  have d0 : P.oDom0 = (P.r1Pieces.map Prod.snd).sum + P.r2Len / 2 + P.r3Len / 2 + 1 +
      P.r4Len / 2 := rfl
  have hε := ε_spec P
  rw [length_holePairs]
  split_ifs at hr1 ⊢ with he hp
  · have := hhole he
    omega
  · have := hhole he
    omega
  · omega

/-- **The number of O-dominoes is even** after the window quad (hypothesis `ho` of
`closure_runs`): the window quad is used exactly when it is odd. -/
theorem Os_even (P : Params) (hwin : P.win = 1 → 4 ≤ P.r3Len) :
    Even (P.Os.map Prod.snd).sum := by
  rw [sum_Os, sum_r3Pieces, Nat.even_iff]
  have d0 : P.oDom0 = (P.r1Pieces.map Prod.snd).sum + P.r2Len / 2 + P.r3Len / 2 + 1 +
      P.r4Len / 2 := rfl
  have dw : P.win = P.oDom0 % 2 := rfl
  split_ifs with h
  · have := hwin h
    omega
  · omega

/-- **The pairs for the fives** (hypothesis `hpar` of `closure_runs`): the number of ready-made
pairs of difference 4 (V-dominoes after the window quad, and the hole pair) has the parity of
`F`. -/
theorem pairs4_parity (hq : (P.oDom0 + P.wLen / 2 + P.holePairs.length + P.F) % 2 = 0)
    (hwin : P.win = 1 → 2 ≤ P.wLen) : Even (P.pairs4.length + P.F) := by
  have dw : P.win = P.oDom0 % 2 := rfl
  have dV : P.Vs = P.wPieces := rfl
  rw [length_pairs4, dV, sum_wPieces, Nat.even_iff]
  split_ifs with h
  · have := hwin h
    omega
  · omega

/-! ## 5. The obligation `ParityObl` of `Slide/Spec.lean` -/

/-- LA's `Position` gives the honest subtractions -/
theorem honest_of_position (hn : 9 ≤ P.n) (hpos : Position P) : Honest P := by
  obtain ⟨c_pos, F_lt_a, r2, r3, r4, w, sq, pairs⟩ := hpos
  have dc : P.c = P.S - (P.m + P.ε + P.h + P.ι) := rfl
  have da : P.a = P.m - P.ι - P.c := rfl
  cl_flags P
  exact ⟨hn, by omega, by omega, r2, by omega, by omega, by omega⟩

/-- the hole is inside R1: `p² ≤ n` is odd, hence `≤ τ ≤` the top of R1 (and R1 is odd) -/
theorem hole_inside (n : ℕ) (hn : 9 ≤ n) (E : Eqs (params n)) (he : (params n).ε = 1) :
    (params n).holeOff < (params n).r1Len := by
  have hp := sqp_spec n (by omega)
  have hodd : (sqp n * sqp n) % 2 = 1 := by rw [Nat.mul_mod, hp.1]
  have dsq : (params n).sq = sqp n * sqp n := rfl
  have dho : (params n).holeOff = ((params n).sq - (params n).r1Start) / 2 := rfl
  have e3 : (params n).n = n := rfl
  have hr1 := r1Len_parity E
  have hle := hp.2.1
  obtain ⟨σodd, τodd, σn, τn, eS, h1, eh, ec, ea, ex0, eb, t1, ey0, et, ecS, ecB, er1s, er1,
    er2s, er2, er3s, er3, er4s, er4, ews, ew⟩ := E
  omega

/-- **Theorem 4 with the count mod 4, as LA's `Parity`**, for the board `1..2n`. -/
theorem parity_of_position (n : ℕ) (hn : 9 ≤ n) (hpos : Position (params n)) :
    Slide.Parity (params n) := by
  have hC := counted_params n hn
  have hH := honest_of_position (P := params n) hn hpos
  have E := eqs hC hH
  obtain ⟨_, h1, h2, h3, h4, hw⟩ := theorem4 hC hH
  exact ⟨h1, h2, h3, h4, hw, quads hC hH fun he => hole_inside n hn E he⟩

/-- **The obligation of `ParitySpec`** (`Slide/Spec.lean`). `PackSpec` is not needed. -/
theorem parity_obl : ParityObl := fun n hn _ hpos =>
  parity_of_position n (by unfold n₀ at hn; omega) hpos

/-! ## 6. The abstract slide-graph lemma (PARITY.md, Theorem P, part A) -/

section SlideGraph

variable {V : Type*} [DecidableEq V]

/-- the effect of one slide along the edge `{u, v}`: the parities of `u` and `v` are toggled -/
def toggle (u v : V) : V → ZMod 2 := Pi.single u 1 + Pi.single v 1

/-- the parity patterns that slides along the edges `adj` can produce -/
def reach (adj : V → V → Prop) : Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) {g | ∃ u v, adj u v ∧ g = toggle u v}

theorem zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

theorem toggle_self (u : V) : toggle u u = 0 := by
  funext x
  simp only [toggle, Pi.add_apply, Pi.zero_apply]
  exact zmod2_add_self _

theorem toggle_trans (u w v : V) : toggle u w + toggle w v = toggle u v := by
  funext x
  simp only [toggle, Pi.add_apply]
  have h := zmod2_add_self ((Pi.single w (1 : ZMod 2) : V → ZMod 2) x)
  linear_combination h

/-- sliding along a path toggles exactly its two ends -/
theorem toggle_mem_of_path {adj : V → V → Prop} {u v : V} (h : Relation.ReflTransGen adj u v) :
    toggle u v ∈ reach adj := by
  induction h with
  | refl => rw [toggle_self]; exact Submodule.zero_mem _
  | @tail b c _ hbc ih =>
      rw [← toggle_trans u b c]
      exact Submodule.add_mem _ ih (Submodule.subset_span ⟨b, c, hbc, rfl⟩)

/-- **Slide-graph lemma.** If every vertex is joined to `v₀` by a path of slides and the total
defect `Σ f` is even, then `f` is produced by a set of slides: every parity can be cleared. -/
theorem mem_reach_of_connected [Fintype V] (adj : V → V → Prop) (v₀ : V)
    (hconn : ∀ v, Relation.ReflTransGen adj v v₀) (f : V → ZMod 2) (hf : ∑ v, f v = 0) :
    f ∈ reach adj := by
  have key : f = ∑ v, f v • toggle v v₀ := by
    funext x
    have h1 : ∀ v, (f v • toggle v v₀) x =
        f v * (Pi.single v (1 : ZMod 2) : V → ZMod 2) x +
          f v * (Pi.single v₀ (1 : ZMod 2) : V → ZMod 2) x := fun v => by
      simp [toggle, mul_add]
    rw [Finset.sum_apply]
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hf, zero_mul, add_zero]
    simp [Pi.single_apply]
  rw [key]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (toggle_mem_of_path (hconn v))

/-- **The invariant.** Slides never change the total defect. -/
theorem sum_eq_zero_of_mem_reach [Fintype V] {adj : V → V → Prop} {f : V → ZMod 2}
    (hf : f ∈ reach adj) : ∑ v, f v = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨u, v, -, rfl⟩ := hg
      simp only [toggle, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, if_true]
      exact zmod2_add_self 1
  | zero => simp
  | add g₁ g₂ _ _ h₁ h₂ => simp only [Pi.add_apply, Finset.sum_add_distrib, h₁, h₂, add_zero]
  | smul a g _ h => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h, mul_zero]

/-- **Slide-graph theorem** (connected case): the reachable patterns are exactly those of even
total defect. -/
theorem mem_reach_iff [Fintype V] (adj : V → V → Prop) (v₀ : V)
    (hconn : ∀ v, Relation.ReflTransGen adj v v₀) (f : V → ZMod 2) :
    f ∈ reach adj ↔ ∑ v, f v = 0 :=
  ⟨sum_eq_zero_of_mem_reach, mem_reach_of_connected adj v₀ hconn f⟩

end SlideGraph

end PowerProducts.Slide.Parity
