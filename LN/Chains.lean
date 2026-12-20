import LN.Closure
import LN.Counting

/-!
# The exponents are two chains (agent LN, round 4, task 1)

For `N = 2n` the exponents (`frameExps N`) are the two arithmetic progressions

* the O-chain: the odd numbers in `(N/4, N]`, i.e. `run σ 2 nO`, and
* the V-chain: the numbers `≡ 2 (mod 4)` in `(N/2, N]`, i.e. `run v₀ 4 nV`,

with the closed forms (all divisions are floor divisions, so `omega` handles them for every `N`)

* `sigma N = 2 * ((N/4 + 1)/2) + 1`   — the least odd number `> N/4`,
* `nO N = (N+1)/2 - (N/4 + 1)/2`        — the number of odd numbers in `(N/4, N]`,
* `vzero N = 4 * ((N/2 + 2)/4) + 2`    — the least number `≡ 2 (mod 4)` that is `> N/2`,
* `nV N = (N+2)/4 - (N/2 + 2)/4`        — the number of those in `(N/2, N]`,
* `tau N = 2 * ((N/2 + 1)/2) - 1`      — the greatest odd number `≤ N/2` (for `N ≥ 2`).

Main result: `frameExps_perm_chains : (frameExps N).Perm (run (sigma N) 2 (nO N) ++ run (vzero N) 4 (nV N))`.
`mem_run2`, `mem_run4` describe run membership in `omega`-usable form; `sigma_spec`, `tau_spec`,
`vzero_spec` are the defining properties.
-/

namespace PowerProducts.TileFrame

/-! ## Run membership -/

theorem mem_run_iff {a d len x : ℕ} : x ∈ run a d len ↔ ∃ i, i < len ∧ x = a + d * i := by
  simp only [run, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

/-- membership in a run of step 2, in `omega` form -/
theorem mem_run2 {a len x : ℕ} : x ∈ run a 2 len ↔ a ≤ x ∧ x < a + 2 * len ∧ x % 2 = a % 2 := by
  rw [mem_run_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨(x - a) / 2, by omega, by omega⟩

/-- membership in a run of step 4, in `omega` form -/
theorem mem_run4 {a len x : ℕ} : x ∈ run a 4 len ↔ a ≤ x ∧ x < a + 4 * len ∧ x % 4 = a % 4 := by
  rw [mem_run_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨(x - a) / 4, by omega, by omega⟩

/-- membership in a run of step 8, in `omega` form -/
theorem mem_run8 {a len x : ℕ} : x ∈ run a 8 len ↔ a ≤ x ∧ x < a + 8 * len ∧ x % 8 = a % 8 := by
  rw [mem_run_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨(x - a) / 8, by omega, by omega⟩

theorem length_run (a d len : ℕ) : (run a d len).length = len := by simp [run]

theorem nodup_run {a d : ℕ} (hd : 0 < d) (len : ℕ) : (run a d len).Nodup := by
  unfold run
  refine List.Nodup.map (fun i j h => ?_) List.nodup_range
  have : d * i = d * j := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left hd this

theorem run_succ_left (a d k : ℕ) : run a d (k + 1) = a :: run (a + d) d k := by
  rw [add_comm k 1, run_split]
  simp [run]

theorem run_succ_right (a d k : ℕ) : run a d (k + 1) = run a d k ++ [a + d * k] := by
  rw [run_split]
  simp [run]

/-! ## The chain parameters -/

/-- the least odd number `> N/4` (the bottom of the O-chain) -/
def sigma (N : ℕ) : ℕ := 2 * ((N / 4 + 1) / 2) + 1

/-- the number of odd exponents -/
def nO (N : ℕ) : ℕ := (N + 1) / 2 - (N / 4 + 1) / 2

/-- the least number `≡ 2 (mod 4)` that is `> N/2` (the bottom of the V-chain) -/
def vzero (N : ℕ) : ℕ := 4 * ((N / 2 + 2) / 4) + 2

/-- the number of exponents `≡ 2 (mod 4)` -/
def nV (N : ℕ) : ℕ := (N + 2) / 4 - (N / 2 + 2) / 4

/-- the greatest odd number `≤ N/2` (for `N ≥ 2`) -/
def tau (N : ℕ) : ℕ := 2 * ((N / 2 + 1) / 2) - 1

theorem sigma_spec (N : ℕ) : sigma N % 2 = 1 ∧ N < 4 * sigma N ∧ 4 * (sigma N - 2) ≤ N := by
  unfold sigma; omega

theorem vzero_spec (N : ℕ) : vzero N % 4 = 2 ∧ N < 2 * vzero N ∧ 2 * (vzero N - 4) ≤ N := by
  unfold vzero; omega

theorem tau_spec {N : ℕ} (hN : 2 ≤ N) : tau N % 2 = 1 ∧ 2 * tau N ≤ N ∧ N < 2 * (tau N + 2) := by
  unfold tau; omega

/-- the top of the O-chain is the greatest odd number `≤ N` -/
theorem oChain_top {N : ℕ} (hN : 1 ≤ N) : sigma N + 2 * (nO N - 1) = 2 * ((N + 1) / 2) - 1 ∧ 1 ≤ nO N := by
  unfold sigma nO; omega

/-- the top of the V-chain is the greatest number `≡ 2 (mod 4)` that is `≤ N` -/
theorem vChain_top {N : ℕ} (hN : 6 ≤ N) :
    vzero N + 4 * (nV N - 1) = 4 * ((N + 2) / 4) - 2 ∧ 1 ≤ nV N := by
  unfold vzero nV; omega

theorem nO_add_nV (N : ℕ) : nO N + nV N = (frameExps N).length := by
  rw [card_frameExps]; rfl

/-! ## The exponents are the two chains -/

theorem mem_chains {N x : ℕ} :
    x ∈ run (sigma N) 2 (nO N) ++ run (vzero N) 4 (nV N) ↔ x ∈ frameExps N := by
  rw [List.mem_append, mem_run2, mem_run4, mem_frameExps]
  unfold sigma nO vzero nV
  omega

theorem nodup_chains (N : ℕ) : (run (sigma N) 2 (nO N) ++ run (vzero N) 4 (nV N)).Nodup := by
  rw [List.nodup_append]
  refine ⟨nodup_run (by norm_num) _, nodup_run (by norm_num) _, ?_⟩
  intro a ha b hb hab
  rw [mem_run2] at ha
  rw [mem_run4] at hb
  have := sigma_spec N
  have := vzero_spec N
  omega

theorem nodup_frameExps (N : ℕ) : (frameExps N).Nodup :=
  List.Nodup.filter _ List.nodup_range'

/-- **Task 1.** The exponents are the O-chain followed by the V-chain. -/
theorem frameExps_perm_chains (N : ℕ) :
    (frameExps N).Perm (run (sigma N) 2 (nO N) ++ run (vzero N) 4 (nV N)) := by
  rw [List.perm_ext_iff_of_nodup (nodup_frameExps N) (nodup_chains N)]
  intro x; exact mem_chains.symm

end PowerProducts.TileFrame
