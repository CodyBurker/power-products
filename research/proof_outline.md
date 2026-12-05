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
* singleton pairs (by parity) → isolated rough partner pairs (o, o+D). **Lemma E1 (PROVEN,
  paper; proof variant `class_scheme.PROOF = True`: singleton of an odd class = its top element,
  leftover pair of a difference = the top pair, partner o anywhere in [α, M − D), α = ⌊A/6⌋ + 1).**
  Process the pairs in order i = 0, 1, …. The number of o ∈ [α, M − D) with o, o + D both
  7-rough is ≥ 15·⌊(M − α − D)/210⌋ (per period #{r : r, r + D coprime to 210} =
  ∏_{p=3,5,7}(p − 1 − [p ∤ D]) ≥ 1·3·5). Before pair i, 2i rough cells are used; the blocked
  cells (used or row-neighbour of a used cell) number ≤ 6i, and each kills ≤ 2 values of o
  (o = v or o + D = v). So a partner exists if 15⌊(M − α − D_i)/210⌋ > 12 i (plus slack for
  the parity-swap gadget). D = 210 is never needed (pairing skips it).
  **Exact check for every n** (`research/scratch/singleton_count.py`: singleton positions are
  s·ρ_{i1−1} and top pairs from period tables, O(#classes) ≈ 2 ms per n;
  `research/scratch/e1_scan.py`, log `data/explicit/e1_scan.log`): holds for all n from
  ≈ 25 740 on (scan to 10⁶ running; fails below, where the class sweep covers).
  **Analytic for A ≥ 1.9·10⁶ (n ≳ 10⁶):** (a) |S| ≤ 3Ψ(A, 7) (odd classes ≤ #classes ≤ Ψ;
  leftover differences are distinct 7-smooth D < A) and Ψ(x, 7) ≤ (ln x + ln 210)⁴/(24 ln2 ln3
  ln5 ln7) (unit cubes in a simplex). (b) every T0-min s ∈ (A/6, A] is a size-1 class {s}, hence a
  singleton; odd T0-mins 9^b5^c7^d and even ones 4^a9^b5^c7^d (a ≥ 1) meet every [x, 1.103x]
  for x ≥ 10⁵ (finite check on [10⁵, 9·10⁵] resp. [10⁵, 5·10⁵], then multiply by 9 resp. 5),
  so consecutive same-parity singletons are ≤ 0.104A apart and D ≤ 0.21A (one skip). Then
  15⌊0.623A/210⌋ ≥ 0.0445A − 15 > 18Ψ(A) + 105 for A ≥ 1.9·10⁶ (and the difference
  increases with A).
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
* (Z2) parity: two blocks go first to each of ≤ 4 gadget types whose parity vectors dv + du span
  F2⁴ (greedy by type size; e.g. (e1,e2), (d5,e1), (d7,e1) give (1,1,0,0), (1,0,1,0), (1,0,0,1)
  — all of even weight — and ((3,0,0,−1),(2,−1,0,0)) gives (1,1,0,1)). Swapping one block per
  F2 pivot fixes any parity vector. PROVEN (finite fact about the fixed types + #blocks ≥ 8).
* (Z1) basis completeness. Rules in `clean_balance.assign_clean`: (A0) after the parity blocks,
  PRE = 210 blocks each go to the types (d7,e1), (d5,e1), (e1,e2) — so every basis direction
  owns ≥ 210 coefficients in {1, 2} (one 1 at least, by ones-balancing) and is complete up to
  211; (A1) all other squares are dealt to types in proportion to the type sizes, sorted by
  max(p, q); squares with max(p, q) > BIG = 5000 go to the (e1, e2) type only; (A2) orientation:
  a basis direction takes the larger coefficient (alternating when both are basis).
  Argument: d5, d7 only get coefficients ≤ 5000; after the blocks their next coefficients come
  from squares in increasing max order; each rough square (210, Δ) with Δ ≤ 210 dealt to a
  d5/d7 type gives that direction 210, so after ≤ 24 of them the prefix exceeds 5000 — and
  every coefficient up to 210 was already covered by the 210 blocks. e1, e2 get the big squares;
  their prefix before the first square with max > 5000 is ≥ 210·(#rough squares with Δ ≤ 210 in
  the e1/e2 types)/2 ≈ A ≥ every coefficient (all coefficients are < 0.84 A: spans of squares in
  E \ I are below M − A/6, in I below |I|). Needs: #blocks ≥ 8 + 630 (i.e. |I| ≳ 2600 + 4·#holes;
  by (B) true for n ≳ 3·10⁴) and #rough squares with Δ ≤ 210 ≥ C·A (a count from the rough
  rows). **Measured** completeness ratio min (1 + prefix)/c ≥ 9.8 (n = 6000), ≥ 18 for
  n ≥ 2·10⁴; 248/248 sampled n in [6000, 30000] verified. Write-up OPEN (routine counting).
* (Z3) basis targets small: residuals of non-basis directions are bounded by their completeness
  defects; S_b = Θ(N·avg span). OPEN (routine).

## What would make this a theorem

1. Write (B), (E), (Z) as explicit inequalities in N with error terms, prove them for N ≥ N₀.
2. Fast per-n checker of the same inequalities (exact class counts) for 10⁵ < n < N₀/2.
3. Either trust the computational ranges or produce Lean certificates for them (stored-solution
   pipeline `scripts/stored_lean.py`; size grows ~ n per certificate, so only feasible to a few
   thousand), and ultimately formalise the construction itself in Lean (the gadget identity and
   the defect calculus already are).
