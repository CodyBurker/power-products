import BinaryDesign.Spec

/-!
# Design L: the exact cell count (`CountSpec`, PROOF.md Lemma 3) — agent COUNT

`designL_count n : CountSpec n` for `n ≥ 4096`:
`qNeed n ≤ |allq n|` and `start1 n + |junkRaw n| + 4·(|allq n| − qNeed n) = colLen n 1`.

Route.
* `runs_sum`: closed form of `Σ runCount` over the free runs (every run is non-empty with
  `d ∣ hi − lo`; the facts come from `BinaryDemand.designL_ineqs_D`, `sig`/`tau` unfolded, and
  `BinaryDemand.designL_psq` for the two runs around the hole `p²` when `n ≡ 1 mod 4`).
* `BinaryDemand.designL_cut_junk`: run cutting conserves elements.
* `BinaryDemand.designL_cell_count_D` with the total from `Cover.sum_colLen` (O1).
* combine by `omega`.
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- I0–I6 of `BinaryDemand.designL_ineqs_D` in `DesignL`'s vocabulary -/
theorem count_ineqs {n : ℕ} (hn : 4096 ≤ n) :
    cD n ≤ mD n ∧ FD n ≤ aD n ∧ 16 * aD n + 32 ≤ 2 * n ∧ 8 * aD n + 16 * cD n + 20 ≤ 2 * n ∧
      8 * aD n + 8 * cD n + 16 * HD n + 60 ≤ 2 * n ∧ 2 * cD n + 4 * FD n + 2 ≤ 4 * aD n ∧
      8 * aD n + 32 * HD n + 124 ≤ 2 * n :=
  BinaryDemand.designL_ineqs_D hn

/-- Lemma 5 (`BinaryDemand.designL_psq`) in `DesignL`'s vocabulary -/
theorem count_psq {n : ℕ} (hn : 4096 ≤ n) :
    pD n % 2 = 1 ∧ tau n + 2 * cD n + 4 * FD n + 2 < pD n * pD n ∧ pD n * pD n + 3 < x0 n := by
  obtain ⟨h1, -, -, -, -, h6, h7⟩ := BinaryDemand.designL_psq hn
  exact ⟨h1, h6, h7⟩

/-- a step-2 run `(lo, hi, 2)` with `hi = A − B`, `lo ≤ hi`, `hi − lo` even, in additive form -/
theorem rc2_of {lo hi A B : ℕ} (hhi : hi + B = A) (hle : lo + B ≤ A) (hp : (A + lo + B) % 2 = 0) :
    lo + 2 * runCount (lo, hi, 2) + B = A + 2 := by
  unfold runCount; dsimp only; omega

/-- a step-4 run `(lo, hi, 4)` with `hi = A − B`, `lo ≤ hi`, `4 ∣ hi − lo`, in additive form -/
theorem rc4_of {lo hi A B : ℕ} (hhi : hi + B = A) (hle : lo + B ≤ A) (hp : (A + 3 * lo + 3 * B) % 4 = 0) :
    lo + 4 * runCount (lo, hi, 4) + B = A + 4 := by
  unfold runCount; dsimp only; omega

/-- `σ`, `τ` by residue of `n` mod 4 -/
theorem sig_tau_res {n : ℕ} (hn : 1 ≤ n) :
    (n % 4 = 0 ∧ 2 * sig n = n + 2 ∧ tau n + 1 = n) ∨ (n % 4 = 1 ∧ 2 * sig n = n + 1 ∧ tau n = n) ∨
    (n % 4 = 2 ∧ 2 * sig n = n + 4 ∧ tau n + 1 = n) ∨ (n % 4 = 3 ∧ 2 * sig n = n + 3 ∧ tau n = n) := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  unfold sig tau
  rcases h with h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩) <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)) <;> omega
  · refine Or.inr (Or.inr (Or.inr ⟨h, ?_, ?_⟩)) <;> omega

/-- the arithmetic core of `runs_sum` (plain variables: `s = σ`, `t = τ`, `g = ε`, `z = ζ`,
`T = m − F`, `Rᵢ` the run counts; `R67` the M′ count, split or not at `p²`) -/
theorem runs_sum_core (n s t a c F H g z T R1 R3 R4 R5 R67 : ℕ)
    (hst : (n % 4 = 0 ∧ 2 * s = n + 2 ∧ t + 1 = n) ∨ (n % 4 = 1 ∧ 2 * s = n + 1 ∧ t = n) ∨
      (n % 4 = 2 ∧ 2 * s = n + 4 ∧ t + 1 = n) ∨ (n % 4 = 3 ∧ 2 * s = n + 3 ∧ t = n))
    (hg : (n % 4 = 1 ∧ g = 1) ∨ (n % 4 ≠ 1 ∧ g = 0))
    (hz : (n % 4 = 2 ∧ z = 1) ∨ (n % 4 ≠ 2 ∧ z = 0))
    (hT : T + F = a + c)
    (e1 : s + 2 * a + 2 * g + 2 * R1 + 4 * c = t + 2)
    (e3 : 3 * s + 4 * a + 2 * R3 + 1 = 2 * n + 2)
    (e4 : 2 * s + 4 * a + 4 * g + 8 * H + 8 + 4 * R4 + 4 * c = 2 * t + 4)
    (e5 : 2 * s + 4 * a + 4 * g + 8 * H + 19 + 2 * R5 + 4 = 3 * s + 2 * a + 2)
    (e67 : t + 2 * c + 2 + 4 * F + 2 * R67 + 3 + 2 * g = 2 * s + 4 * a + 4 * g + 2) :
    R1 + c + R3 + R4 + R5 + R67 + 13 + 2 * z + 3 * T + 5 * F + 6 * H + g + (n + 1) / 2 =
      n + 2 * ((n + 2) / 4) := by
  omega

set_option maxHeartbeats 1000000 in
/-- **Closed form of the number of free-run elements.** All exponents minus those of the atoms
(`3(m−F) + 5F + 6H`), the three coins (12), the hole (1), the element `1` (`2ζ`: it is an
exponent only for `n ≡ 2`, and then it is junk, not a run element) and the gadget (`ε`). -/
theorem runs_sum {n : ℕ} (hn : 4096 ≤ n) :
    ((runs n).map runCount).sum + 13 + 2 * start1 n + 3 * (mD n - FD n) + 5 * FD n +
      6 * HD n + gad n + (n + 1) / 2 = n + 2 * ((n + 2) / 4) := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6⟩ := count_ineqs hn
  obtain ⟨hp, hp1, hp2⟩ := count_psq hn
  have hP : (pD n * pD n) % 2 = 1 := by rw [Nat.mul_mod, hp]
  have hc : 256 ≤ cD n := by unfold cD; omega
  have hst := sig_tau_res (n := n) (by omega)
  have ha : aD n + cD n = mD n := by unfold aD; omega
  have hT : mD n - FD n + FD n = mD n := by omega
  have hx0 : x0 n = 2 * sig n + 4 * aD n + 4 * gad n := rfl
  have hx1 : x1 n = x0 n + 8 * HD n := rfl
  have hxi : xi n = tau n + 2 * cD n + 2 := rfl
  have hg : (n % 4 = 1 ∧ gad n = 1) ∨ (n % 4 ≠ 1 ∧ gad n = 0) := by
    unfold gad; split_ifs <;> simp_all
  have hz : (n % 4 = 2 ∧ start1 n = 1) ∨ (n % 4 ≠ 2 ∧ start1 n = 0) := by
    unfold start1; split_ifs <;> simp_all
  unfold runs
  generalize pD n * pD n = P at *
  generalize mD n - FD n = T at *
  have e1 := rc2_of (lo := sig n + 2 * aD n + 2 * gad n) (hi := tau n - 4 * cD n) (A := tau n)
    (B := 4 * cD n) (by omega) (by omega) (by omega)
  have e2 := rc2_of (lo := tau n - 2 * cD n + 2) (hi := tau n) (A := tau n) (B := 0)
    (by omega) (by omega) (by omega)
  have e2' : tau n - 2 * cD n + 2 + 2 * cD n = tau n + 2 := by omega
  have e3 := rc2_of (lo := 3 * sig n + 4 * aD n) (hi := 2 * n - 1) (A := 2 * n) (B := 1)
    (by omega) (by omega) (by omega)
  have e4 := rc4_of (lo := x1 n + 8) (hi := 2 * tau n - 4 * cD n) (A := 2 * tau n)
    (B := 4 * cD n) (by omega) (by omega) (by omega)
  have e5 := rc2_of (lo := x1 n + 19) (hi := 3 * sig n + 2 * aD n - 4) (A := 3 * sig n + 2 * aD n)
    (B := 4) (by omega) (by omega) (by omega)
  have h2 : runCount (tau n - 2 * cD n + 2, tau n, 2) = cD n := by omega
  clear e2 e2'
  have e6' := rc2_of (lo := xi n + 4 * FD n) (hi := x0 n - 3) (A := x0 n) (B := 3)
    (by omega) (by omega) (by omega)
  split_ifs with h1
  · have e6 := rc2_of (lo := xi n + 4 * FD n) (hi := P - 2) (A := P) (B := 2)
      (by omega) (by omega) (by omega)
    have e7 := rc2_of (lo := P + 2) (hi := x0 n - 3) (A := x0 n) (B := 3)
      (by omega) (by omega) (by omega)
    have hc := runs_sum_core n (sig n) (tau n) (aD n) (cD n) (FD n) (HD n) (gad n) (start1 n) T
      (runCount (sig n + 2 * aD n + 2 * gad n, tau n - 4 * cD n, 2))
      (runCount (3 * sig n + 4 * aD n, 2 * n - 1, 2))
      (runCount (x1 n + 8, 2 * tau n - 4 * cD n, 4))
      (runCount (x1 n + 19, 3 * sig n + 2 * aD n - 4, 2))
      (runCount (xi n + 4 * FD n, P - 2, 2) + runCount (P + 2, x0 n - 3, 2))
      hst hg hz (by omega) e1 e3 (by omega) (by omega) (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
      List.nil_append, h2]
    clear * - hc
    omega
  · have hc := runs_sum_core n (sig n) (tau n) (aD n) (cD n) (FD n) (HD n) (gad n) (start1 n) T
      (runCount (sig n + 2 * aD n + 2 * gad n, tau n - 4 * cD n, 2))
      (runCount (3 * sig n + 4 * aD n, 2 * n - 1, 2))
      (runCount (x1 n + 8, 2 * tau n - 4 * cD n, 4))
      (runCount (x1 n + 19, 3 * sig n + 2 * aD n - 4, 2))
      (runCount (xi n + 4 * FD n, x0 n - 3, 2))
      hst hg hz (by omega) e1 e3 (by omega) (by omega) (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
      List.nil_append, h2]
    clear * - hc
    omega

/-- L2's copy of `pairUp` agrees with ours (structural recursion: not by `rfl`) -/
theorem pairUp_eq (d : ℕ) : ∀ l : List ℕ, BinaryDemand.pairUp d l = pairUp d l
  | [] => by rw [BinaryDemand.pairUp, pairUp]
  | [_] => by rw [BinaryDemand.pairUp, pairUp]
  | _ :: _ :: l => by rw [BinaryDemand.pairUp, pairUp, pairUp_eq d l]; rfl

theorem junkRaw_eq (n : ℕ) : BinaryDemand.junkRaw n = junkRaw n := by
  unfold BinaryDemand.junkRaw junkRaw
  rw [pairUp_eq, pairUp_eq]
  rfl

/-- run cutting conserves elements (`BinaryDemand.designL_cut_junk`) in `DesignL`'s vocabulary -/
theorem count_cut (n : ℕ) :
    4 * ((runs n).map (fun r => runCount r / 4)).sum
      + 4 * ((pairUp 2 (spares n 2)).1.length + (pairUp 4 (spares n 4)).1.length)
      + (junkRaw n).length
      = ((runs n).map runCount).sum + 1 + start1 n := by
  have h := BinaryDemand.designL_cut_junk n
  rw [pairUp_eq, pairUp_eq, junkRaw_eq] at h
  exact h

/-- `|allq| = 3 + |looses| + Σ ⌊runCount/4⌋` -/
theorem allq_length (n : ℕ) :
    (allq n).length = 3 + ((pairUp 2 (spares n 2)).1.length + (pairUp 4 (spares n 4)).1.length)
      + ((runs n).map (fun r => runCount r / 4)).sum := by
  simp [allq, coins, looses, quads, runQuads, List.length_flatMap]
  omega

/-- the cell count of Design L (`BinaryDemand.designL_cell_count_D` with O1's total) -/
theorem count_cells {n : ℕ} (hn : 4096 ≤ n) :
    3 * (mD n - FD n) + 5 * FD n + 6 * HD n + 4 * qNeed n + colLen n 1 + gad n + (n + 1) / 2 =
      n + 2 * ((n + 2) / 4) := by
  have htot : ((BinaryDemand.colKeys n).map (BinaryDemand.colLen n)).sum +
      BinaryDemand.colLen n 1 = (n / 2 + 1) / 2 + (n + 2) / 4 + n / 2 :=
    Cover.sum_colLen (n := n) (by omega)
  exact BinaryDemand.designL_cell_count_D hn (by omega)

/-- the junk fits in column 1 with two cells to spare (`BinaryDemand.designL_J`) -/
theorem count_J {n : ℕ} (hn : 4096 ≤ n) : (junkRaw n).length + 2 ≤ colLen n 1 := by
  have h := BinaryDemand.designL_J hn
  rw [junkRaw_eq] at h
  exact h

/-- **The cell count identity** `4·|allq| + |junkRaw| + ζ = 4·qNeed + L₁`. -/
theorem count_identity {n : ℕ} (hn : 4096 ≤ n) :
    4 * (allq n).length + (junkRaw n).length + start1 n = 4 * qNeed n + colLen n 1 := by
  have h1 := runs_sum hn
  have h2 := count_cut n
  have h3 := allq_length n
  have h4 := count_cells hn
  omega

/-- **Count** (`PROOF.md` Lemma 3): for `n ≥ 4096` the columns `k ≥ 3` find all their 4-groups
in `allq n`, and the raw junk with the leftover 4-groups fills column 1 exactly. -/
theorem designL_count (n : ℕ) (hn : 4096 ≤ n) : CountSpec n := by
  have h := count_identity hn
  have hJ := count_J hn
  have hz : start1 n ≤ 1 := by unfold start1; split_ifs <;> omega
  refine ⟨by omega, by omega⟩

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.runs_sum
#print axioms PowerProducts.DesignL.designL_count
#print axioms PowerProducts.DesignL.count_identity
