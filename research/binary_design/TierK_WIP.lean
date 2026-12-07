import Mathlib.Tactic

/-!
# WIP, UNCHECKED (2026-12-07 01:43 UTC): (K′) of `PROOF.md` §5 as one `omega` goal

Status: CONJ as a Lean statement. The single check run (`lake env lean`) was killed for lack of
memory before it reported anything, so this file has never compiled. It is not part of the
verified files of this directory. The mathematics is PAPER (`PROOF.md` §5) and TESTED
(`verify.py`, `iface`). If `omega` is too heavy, first replace each `(x / 2 + 1) / 4` by a
variable `q` with the hypothesis `x ≤ 8 * q + 7`, which is all the proof uses.
-/

namespace DesignL.WIP

/-- (K′) of `PROOF.md` §5, in the form of the run list `runs` of
`research/binary_final/DesignL.lean` (natural numbers, truncated subtraction, `N = 2n`):
the five summands of `hK` are `runCount r / 4` for the odd runs R1, R2, U, M″ and (as `qM`) M′,
which is split at the hole `P = p²` when `ε = 1`. `K` is the number of block quads of odd
numbers that stay in the columns `k ≥ 3`, `s` the number of dissolved (surplus) quads, `L` the
length of column 1. Conclusion: the level of the C-triples (size `4c`) is reachable. -/
theorem tierK (N σ τ m c a F H ε P K s L qM : ℕ) (hN : 8192 ≤ N) (hε : ε ≤ 1)
    (hσ1 : N < 4 * σ) (hσ2 : 4 * σ ≤ N + 8) (hτ1 : 2 * τ ≤ N) (hτ2 : N ≤ 2 * τ + 2)
    (hc1 : 32 * c ≤ N) (hc2 : N < 32 * (c + 1)) (ha : a = m - c)
    (hm2 : 128 * m ≤ 11 * N + 512) (hF : 512 * F ≤ 9 * N + 1536)
    (hH : 1024 * H ≤ 9 * N + 3072) (hs : 4 * s ≤ L) (hL : 512 * L ≤ N)
    (hM : (ε = 0 ∧ qM = ((2 * σ + 4 * a + 4 * ε - 3 - (τ + 2 * c + 2 + 4 * F)) / 2 + 1) / 4) ∨
      (ε = 1 ∧ τ + 2 * c + 2 + 4 * F + 2 ≤ P ∧ P + 2 ≤ 2 * σ + 4 * a + 4 * ε - 3 ∧
        qM = ((P - 2 - (τ + 2 * c + 2 + 4 * F)) / 2 + 1) / 4
          + ((2 * σ + 4 * a + 4 * ε - 3 - (P + 2)) / 2 + 1) / 4))
    (hK : ((τ - 4 * c - (σ + 2 * a + 2 * ε)) / 2 + 1) / 4
        + ((τ - (τ - 2 * c + 2)) / 2 + 1) / 4
        + ((N - 1 - (3 * σ + 4 * a)) / 2 + 1) / 4
        + ((3 * σ + 2 * a - 4 - (2 * σ + 4 * a + 4 * ε + 8 * H + 19)) / 2 + 1) / 4
        + qM ≤ K + s) :
    4 * c ≤ 8 * K + 8 := by
  omega

end DesignL.WIP
