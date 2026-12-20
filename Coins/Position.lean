import Coins.Cover
import Coins.Room

/-!
# Coins — room and capacity: `position_obl`, `capacity_obl` (agent LF, on Agent D's `KRoom`)

`kp n` is Agent D's parameter record for `params n` (`tl = log₂ N`, `K = #bank`).

* `kbase`: `KBase (kp n)` from `CountSpec n` (chain ends by definition, `log_lin`);
* `root_spec`: `p = root N` is odd with `p² < N < (p+2)²`; `ksq`: `KSq (kp n)` for `d = −1`;
* `position_obl : PositionObl` from D's `k_room`, `k_room_sq` (I2 below `p²`: D gives `≤ p² + 1`,
  both sides are odd);
* `length_bank_ge`: the bank holds at least the coins of the top O-run; `capacity_obl :
  CapacityObl` from D's `B.change`, `Q.change`, `B.offset`.
-/

set_option linter.deprecated false

namespace PowerProducts.Coins

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

/-- Agent D's record for `params n` -/
def kp (n : ℕ) : KRoom.KParams :=
  { n := n, σ := (params n).σ, τ := (params n).τ, T := (params n).T, F := (params n).F,
    H := (params n).H, p := (params n).p, tl := Nat.log 2 (2 * n), K := (params n).bank.length }

/-! ## The logarithm, linearised -/

theorem log_lin : ∀ L : ℕ, 1024 * L ≤ 2 ^ L + 10240
  | 0 => by norm_num
  | L + 1 => by
      have ih := log_lin L
      rcases Nat.lt_or_ge L 10 with h | h
      · have hpos : 0 < 2 ^ (L + 1) := Nat.two_pow_pos _
        omega
      · have h2 : 2 ^ 10 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h
        rw [pow_succ]
        omega

theorem log_le (N : ℕ) (hN : 1 ≤ N) : 1024 * Nat.log 2 N ≤ N + 10240 :=
  (log_lin _).trans (Nat.add_le_add_right (Nat.pow_log_le_self 2 (by omega)) _)

/-! ## `KBase` -/

theorem kbase (n : ℕ) (hn : 1024 ≤ n) (hC : CountSpec n) : KRoom.KBase (kp n) := by
  obtain ⟨⟨t1, t2⟩, ⟨f1, f2⟩, ⟨h1, h2⟩⟩ := hC
  have hτ : (kp n).τ + 1 = 2 * ((2 * n / 2 + 1) / 2) := by
    show tau (2 * n) + 1 = _
    unfold tau; omega
  exact ⟨hn, rfl, hτ, log_le (2 * n) (by omega), t1, t2, f1, f2, h1, h2⟩

/-! ## The root of the square -/

/-- `p = root N` is odd and `p² < N < (p+2)²` (`N ≥ 2` even) -/
theorem root_spec (N : ℕ) (hN : 2 ≤ N) (he : N % 2 = 0) :
    root N % 2 = 1 ∧ root N * root N < N ∧ N < root N * root N + 4 * root N + 4 := by
  have h1 : Nat.sqrt (N - 1) * Nat.sqrt (N - 1) ≤ N - 1 := Nat.sqrt_le _
  have h2 : N - 1 < (Nat.sqrt (N - 1) + 1) * (Nat.sqrt (N - 1) + 1) := Nat.lt_succ_sqrt _
  have hs1 : 1 ≤ Nat.sqrt (N - 1) := by
    by_contra h
    have h0 : Nat.sqrt (N - 1) = 0 := by omega
    rw [h0] at h2
    omega
  have hp : root N = if Nat.sqrt (N - 1) % 2 = 1 then Nat.sqrt (N - 1) else
      Nat.sqrt (N - 1) - 1 := rfl
  generalize Nat.sqrt (N - 1) = s at *
  have hodd : root N % 2 = 1 := by rw [hp]; split_ifs <;> omega
  have hle : root N ≤ s := by rw [hp]; split_ifs <;> omega
  have hge : s + 1 ≤ root N + 2 := by rw [hp]; split_ifs <;> omega
  generalize root N = p at *
  have m1 : p * p ≤ s * s := Nat.mul_le_mul hle hle
  have m2 : (s + 1) * (s + 1) ≤ (p + 2) * (p + 2) := Nat.mul_le_mul hge hge
  have e : (p + 2) * (p + 2) = p * p + 4 * p + 4 := by ring
  have hpar : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hodd]
  refine ⟨hodd, by omega, ?_⟩
  rw [e] at m2
  omega

/-- `KSq (kp n)` for `d = −1`, `n ≥ 4096` -/
theorem ksq (n : ℕ) (hn : 4096 ≤ n) (hC : CountSpec n) (hd : FC.dn n = 1) : KRoom.KSq (kp n) := by
  obtain ⟨-, r2, r3⟩ := root_spec (2 * n) (by omega) (by omega)
  have hp : (kp n).p = root (2 * n) := rfl
  have hpl : (kp n).pl = 1 := hd
  have hnn : (kp n).n = n := rfl
  refine { toKBase := kbase n (by omega) hC, hpl := hpl, pp1 := ?_, pp2 := ?_, p32 := ?_ }
  · rw [hp, hnn]; exact r2
  · rw [hp, hnn]; exact r3
  · rw [hp, hnn]
    by_contra h
    have h64 : root (2 * n) * root (2 * n) < 64 * root (2 * n) := by omega
    have := Nat.lt_of_mul_lt_mul_right h64
    omega

/-! ## `PositionObl` -/

/-- **`Position (params n)`** for `n ≥ n₀`, from the counts (Agent D's `k_room`, `k_room_sq`). -/
theorem position_spec (n : ℕ) (hn : n₀ ≤ n) (hC : CountSpec n) : Position (params n) := by
  have hn' : 4096 ≤ n := hn
  have B := kbase n (by omega) hC
  obtain ⟨I1, I2, I3⟩ := KRoom.k_room B
  obtain ⟨b1, b2, b3, b4, -⟩ := KRoom.B.lin B
  have hσ : (params n).σ % 2 = 1 := (sigma_spec (2 * n)).1
  have ea : (kp n).a₀ = (params n).a0 := rfl
  have eΔ1 : (kp n).Δ = 2 * (params n).T + 2 * ((params n).T % 2) := rfl
  have eΔ2 : (params n).Δ = 4 * (((params n).T + 1) / 2) := rfl
  have eΔ : (kp n).Δ = (params n).Δ := by omega
  have eT : (kp n).T = (params n).T := rfl
  have eF : (kp n).F = (params n).F := rfl
  have eH : (kp n).H = (params n).H := rfl
  have eτ : (kp n).τ = (params n).τ := rfl
  have en : (kp n).n = n := rfl
  have etl : (kp n).tl = Nat.log 2 (2 * n) := rfl
  have ea0 : (params n).a0 = (params n).σ + 2 * (params n).dn := rfl
  have eb0 : (params n).b0 = 2 * (params n).a0 := rfl
  have eE : (params n).E = (params n).a0 + (params n).Δ + 2 * (params n).T := rfl
  have eom : (params n).om = (params n).b0 + (params n).Δ + 4 * (params n).T := rfl
  have ede : (params n).de = (params n).E + 6 * (params n).F + (params n).Δ := rfl
  have eN : (params n).N = 2 * n := rfl
  have etop : (params n).top = if (params n).dn = 1 then (params n).p ^ 2 else (params n).N + 1 :=
    rfl
  have edn : (params n).dn = FC.dn n := rfl
  rw [ea, eΔ, eT, eF, eτ] at I1
  rw [ea, eΔ, eT, eF, en] at I2
  rw [eΔ, eH] at I3
  rw [en, etl, eT] at b4
  rw [en, etl] at b2
  have hT1 : 1 ≤ (params n).T := by omega
  rcases FC.dn_cases n with hd | hd
  · rw [edn, hd, if_neg (by norm_num)] at etop
    exact ⟨by omega, by omega, I3, hT1, fun h => by rw [edn] at h; omega⟩
  · have S := ksq n hn' hC hd
    obtain ⟨-, J2, -, -⟩ := KRoom.k_room_sq S
    obtain ⟨r1, r2, r3⟩ := root_spec (2 * n) (by omega) (by omega)
    have hp : (kp n).p = root (2 * n) := rfl
    have hp' : (params n).p = root (2 * n) := rfl
    have h32 := S.p32
    rw [hp, en] at h32
    rw [ea, eΔ, eT, eF, hp] at J2
    have hsq : (params n).p ^ 2 = root (2 * n) * root (2 * n) := by rw [hp', sq]
    have hpar : (root (2 * n) * root (2 * n)) % 2 = 1 := by rw [Nat.mul_mod, r1]
    rw [edn, hd, if_pos rfl, hsq] at etop
    have h3 : 3 ≤ root (2 * n) := by
      by_contra h
      have hle : root (2 * n) ≤ 2 := by omega
      have := Nat.mul_le_mul hle hle
      omega
    refine ⟨by omega, by omega, I3, hT1, fun _ => ⟨by rw [hp']; exact r1, by rw [hp']; exact h3,
      by rw [hp']; show 4 * root (2 * n) ≤ n; omega, by rw [hsq, eN]; exact r2⟩⟩

/-- **`PositionObl`.** -/
theorem position_obl : PositionObl := position_spec

/-! ## `CapacityObl` -/

/-- the bank holds at least the coins of the top O-run -/
theorem length_bank_ge (P : Params) :
    (P.top - (P.de + 2 * P.F)) / 2 / 4 ≤ P.bank.length := by
  unfold Params.bank apO Params.Os
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append,
    apStarts, List.length_map, List.length_range, List.append_nil]
  omega

/-- **`Capacity (params n)`** for `n ≥ n₀` (Agent D's `B.change`, `Q.change`, `B.offset`). -/
theorem capacity_spec (n : ℕ) (hn : n₀ ≤ n) (hC : CountSpec n) (hpos : Position (params n)) :
    Capacity (params n) := by
  have hn' : 4096 ≤ n := hn
  have B := kbase n (by omega) hC
  have L := lin_of n (by omega) hpos
  have hK := length_bank_ge (params n)
  have off := KRoom.B.offset B (by show 3072 ≤ n; omega)
  have ea : (kp n).a₀ = (params n).a0 := rfl
  have eΔ1 : (kp n).Δ = 2 * (params n).T + 2 * ((params n).T % 2) := rfl
  have eΔ2 : (params n).Δ = 4 * (((params n).T + 1) / 2) := rfl
  have eΔ : (kp n).Δ = (params n).Δ := by omega
  have eT : (kp n).T = (params n).T := rfl
  have eF : (kp n).F = (params n).F := rfl
  have eK : (kp n).K = (params n).bank.length := rfl
  have en : (kp n).n = n := rfl
  have eN : (params n).N = 2 * n := rfl
  have eE := L.E
  have ede := L.de
  have el1 := L.l1
  rw [eΔ, eT, en] at off
  refine ⟨?_, by rw [eN]; exact off⟩
  rcases FC.dn_cases n with hd | hd
  · have ht := L.top0 hd
    have ch := KRoom.B.change B (by
      rw [ea, eΔ, eT, eF, eK, en]
      have en' : (params n).n = n := rfl
      omega)
    rw [eΔ, eK] at ch
    exact ch
  · obtain ⟨ht, -⟩ := L.top1 hd
    have S := ksq n hn' hC hd
    have hp : (kp n).p * (kp n).p = (params n).p ^ 2 := by rw [sq]; rfl
    have ch := KRoom.Q.change S (by show 1536 ≤ n; omega) (by
      rw [hp, ea, eΔ, eT, eF, eK]
      omega)
    rw [eΔ, eK] at ch
    exact ch

/-- **`CapacityObl`.** -/
theorem capacity_obl : CapacityObl := capacity_spec

end PowerProducts.Coins
