# DISCOVERIES — established results of the beautiful-proof program

Statuses (MISSION §15): LEAN, PAPER, TESTED (domain stated), CONJECTURE, OPEN, REFUTED.
Only LEAN / PAPER / TESTED items belong here; conjectures go to CONJECTURES.md, impossibility
results to OBSTRUCTIONS.md. Newest findings are appended to the log at the end.

Notation: N = 2n. Bases = {x ≤ N : odd(x) ≤ N/4}, in columns k, 2k, 4k, … (k odd ≤ N/4), column
length L(k) = ⌊log2(N/k)⌋ + 1 ≥ 3; column 1 = powers of two. Exponents
E(N) = {x ≤ N : odd(x) > N/4} = odd(N/4, N] ∪ 2·odd(N/4, N/2]. A *tile* = signed zero-sum group
of exponents placed on consecutive cells of one column; its 2-adic contribution D = Σ i·sᵢxᵢ does
not depend on where it starts.

## Baseline (2026-12-19)

### Lean-verified
- The conjecture, all n ≥ 3: `power_products_proven` (master; W1 construction + certificates ≤ 5397).
- Binary Design L: `PowerProducts.DesignL.binaryTheorem` (every n ≥ 4096), library `BinaryDesign/`
  on `exp/binary-final`; audit `scripts/check_binary.sh`. All-n version `power_products_binary`
  (binaryTheorem + certificates 3..4095) written, compile pending the certificate build.
- Binary reduction: columns with zero signed exponent sum + total 2-adic defect 0 ⇒ equal products
  (`BinaryDesign/Compose.lean`; earlier `research/elegant/Binary.lean` `column_design_balanced`).
- 1-D absorber: given a complete sequence of tile sizes (coins 1, 2, 4, levels) and parity, the
  orientations can be chosen with total defect 0 (`Absorber1D` in Compose.lean).
- Split (doubling) facts, `research/elegant_induction/Split.lean` on `exp/elegant-induction`:
  S1 `split_mem/surj/inj`: for N ≡ 0 (mod 8), (x, ±) ↦ 2x ± d(x) (d = 1 for odd x, 2 for x ≡ 2 mod 4)
  is a bijection E(N) × {±} → E(2N); S2 `group_split`: every zero-sum signed group splits into two
  zero-sum children (signs εᵢ with Σ sᵢεᵢdᵢ = 0 exist).
- Universal identities (R6, `research/elegant/Binary.lean`): `gp_ap_balanced`,
  `parallelogram_balanced`, `triple_balanced`. Atom identities of Design L (DesignL.lean §1).

### Established on paper (PAPER)
- R1: |bases| = n + δ, δ = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4) (so |E(N)| = n − δ).
- R3 rigidity: under the column zero-sum rule, for n ≡ 1 (mod 4) the pure binary scheme is
  impossible (one base short); Design L fixes it with the square gadget (p²)^e = p^(2e); for
  n ≡ 2 one cell is surplus (the exponent 1 goes to column 1).
- R4: explicit local rule for the columns of length 3.
- S3 column-length mismatch under doubling: with c_{≥L}(N) = #{odd k ≤ N/2^(L−1)},
  c_{≥L}(2N) − 2c_{≥L}(N) = b_{L−2} − b_{L−1} (bᵢ = binary digits of N): the multiset of column
  lengths at 2N is twice that at N, corrected once per set bit j of N by
  (j+1, j+1) → (j, j+2); for the top bit the two columns are the two halves of column 1.
- Design L v4 (`research/binary_final/ref/PROOF.md`), now fully LEAN.

### Computationally tested (TESTED)
- Doubling chains 64→1024, 72→1152, 88→1408, 120→1920, 104→1664 (`doubling.py`): split all groups,
  one CP-SAT rebalancing per set bit with ≤ 3 helper groups, D by local search: every step worked.
- Binary designs exist for every n in [8, 67] except 9 (CP-SAT); n = 6, 7 infeasible in the binary
  scheme; n = 3, 4, 8, 10–24, 27 by a pure model.
- Explicit families + repair window, n = 10..1500 (≈ 97% first seed).


## Findings log (newest last)

(none yet)
