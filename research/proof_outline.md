# Proof outline for all n (status 2026-12-05, late night)

This is the map from the current state to a complete proof of the conjecture. Each item is marked
PROVEN (Lean), PROVEN (paper), COMPUTATIONALLY VERIFIED, or OPEN. Details of the architecture:
`research/square_architecture.md`.

## The construction ("clean pipeline")

`research/scratch/explicit_construct.py` with `PAIRING = 'class'`, `ASSIGN = 'clean'`:

1. **Bases** (hybrid tiling: T0 tiles {s, 2s, 3s, 6s}, s = 4^a 9^b 5^c 7^d > 1000, plus 49 fixed
   tiles below 1000). Gadget = (tile τ, 7-rough k), cells s·k for s ∈ τ. Take the G = (n − core)/4
   gadgets with the smallest max cell max(τ)·k; A = the largest of these. (Max cells of distinct
   gadgets are distinct, so the base set is {cells of gadgets with max(τ)·k ≤ A}.) One parity
   swap if #odd(E) would be odd.
2. **Core**: fixed balanced set per n mod 4 (`data/tilings/cores.json`).
3. **Exponents** E: partitioned into additive squares by the **class scheme**
   (`research/scratch/class_scheme.py`, ABSORB = 'pairs').
4. **Assignment + balance** by `research/scratch/clean_balance.py`.
5. Gadget identity (PROVEN, `PowerProducts/Square.lean`) turns a zero total defect into a solution.

## Ranges of n

| range | status | evidence |
|---|---|---|
| 3 ≤ n ≤ 1000 | **PROVEN (Lean)** | `solution_of_le_1000` |
| 1000 < n < 6000 | COMPUTATIONALLY VERIFIED (every n) | greedy pipeline, `data/explicit/sweep_greedy.log` |
| 6000 ≤ n ≤ 10⁵ | COMPUTATIONALLY VERIFIED as the sweep finishes (every n) | `data/explicit/class_all_{0,1,2}.log` |
| n > 10⁵ | OPEN: lemmas below | samples OK up to 2·10⁵ |

(Computational checks are exact: permutation of 1..2n and equal prime exponent vectors, by
unique factorisation. They are not Lean-verified.)

## Lemmas needed for n > 10⁵

Write N = 2n, I = (A, N] minus core tops (all of it lies in E), R = 7-rough numbers in (A/6, A].

**(B) Capacity.** G(A) := #{gadgets with max cell ≤ A} = Σ_τ Φ(A / max τ), Φ(x) = #{k ≤ x : k
7-rough} = (8/35)x + O(1). Need: the A defined in step 1 satisfies N − A ≥ c_I·N with explicit
c_I (measured A/N = 0.952–0.955, so |I| ≈ 0.045 N). Proof route: Σ_τ 1/max τ = C/4 with
C = 2.2931 (exact for the hybrid tiling), error terms ≤ #tiles·O(1) = O(Ψ(A, 7)).
**Exact check DONE for every n ≤ 10⁶** (`research/scratch/capacity_check.py`, `all_n`: a sieve
of gadget max cells gives G(A) for all A at once, 0.5 s for n ≤ 2·10⁶; it reproduces the A of the
construction): min |I|/N = 0.0232 (n ∈ [1000, 6000], min |I| = 67), 0.0427 (n ∈ [6000, 10⁵],
min |I| = 514), 0.0456 (n ∈ [10⁵, 5·10⁵]), 0.0460 (n ∈ [5·10⁵, 2·10⁶]). Analytic part for larger
N: |Φ(x) − 8x/35| ≤ 1.514, so |G(A) − (8/35)A·Σ_{max τ ≤ A} 1/max τ| ≤ 1.514·#tiles(A) + t, and
(8/35)·0.965·C/4 = 0.12645 > 1/8 leaves margin 0.00145 N ≫ 1.514·#tiles(A) = O(log⁴ N); the
exact range can be pushed to 10⁸ by the same sieve. Essentially DONE (write-up).

**(E) Exponent partition (class scheme).** Steps and what each needs:
* class pairing + global grouping by difference: always works; produces |S| singletons with
  |S| ≤ #odd classes + 2·#odd-multiplicity differences + 3 ≤ 3Ψ(A, 7) + 3 (crude), measured
  260–935 for n ≤ 2·10⁵.
* singleton pairs (by parity) → isolated rough partner pairs (o, o+D): for each even D the
  number of o in an interval of length 210m with o, o+D 7-rough is ≥ 15m; each used cell blocks
  ≤ 3 cells (itself and its row neighbours), each blocked cell kills ≤ 2 candidates. Sufficient:
  (M − A/6 − D) > 168|S| + 420 and every pair distance D ≤ (M − A/6)/2 (a pair violating this
  takes o + D in I instead). Crude analytic bound: holds for N ≥ 10⁶; with the exact |S| (fast to
  compute per n from the class structure) from N ≈ 1.5·10⁵. OPEN: write out; implement the fast
  per-n check for 10⁵ < n < 5·10⁵.
* rough rows: isolation ⇒ only differences 210, 420 ⇒ ≤ 2 leftover pairs + ≤ 48 top cells, all
  within 420 of M. PROVEN (paper, immediate).
* top interval: partner pairs in I with holes ≥ 7 apart, then **Lemma H** (PROVEN, paper +
  `research/scratch/holes_lemma.py`). Needs |I| ≥ ≈ 2000 (crude counting of placements):
  true for N ≥ 5·10⁴ given (B).

**(Z) Balance (clean rule).** Lemma Z* (PROVEN, paper — `clean_balance.py` docstring and
`square_architecture.md` "(Z) Balance lemma"): if the four basis directions e1, e2, d5, d7 have
complete coefficient multisets, the parity vector is fixable by swapping (1,2)-blocks, and the
basis targets (|t_b| ≤ Σ_δ residual_δ·|coord_b δ|) are ≤ S_b, signs with total zero exist.
Needed for all n > 10⁵:
* (Z1) basis completeness under the proportional sorted assignment (squares with a coefficient
  > BIG = 5000 go to the T0 type (e1, e2)). **Measured margin** min over c > 2 of
  (1 + Σ smaller coefficients)/c on each basis direction (`clean_balance.STATS`): ≥ 13 for
  n = 2·10⁴ … 2·10⁵ (≥ 6.6 at n = 6000), growing with n (≥ 99 at 2·10⁵) — completeness only
  needs ≥ 1, so the proof can afford crude estimates. Former text: each basis direction gets
  a proportional sample of the sorted coefficient sequence, which starts with ≈ |I|/4 blocks
  (1, 2) and grows slowly; the 1s are balanced across directions. OPEN (needs the distribution of
  square sizes from (E) — mostly ≤ 420 — and the type shares, which are fixed fractions).
* (Z2) F2 span of dv + du over block-carrying gadget types = F2⁴: a finite check on the 48 types
  (types are fixed by the tiling; each receives ≫ 4 blocks). OPEN (finite, easy).
* (Z3) basis targets small: residuals of non-basis directions are bounded by their completeness
  defects; S_b = Θ(N·avg span). OPEN (routine).

## What would make this a theorem

1. Write (B), (E), (Z) as explicit inequalities in N with error terms, prove them for N ≥ N₀.
2. Fast per-n checker of the same inequalities (exact class counts) for 10⁵ < n < N₀/2.
3. Either trust the computational ranges or produce Lean certificates for them (stored-solution
   pipeline `scripts/stored_lean.py`; size grows ~ n per certificate, so only feasible to a few
   thousand), and ultimately formalise the construction itself in Lean (the gadget identity and
   the defect calculus already are).
