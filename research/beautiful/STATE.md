# STATE — the beautiful-proof program (orchestrator's running state)

Mission: `research/beautiful/MISSION.md` (owner's text, verbatim; section 13 arrived cut off).
Rules for agents: `research/beautiful/RULES.md`. This file is kept current by the orchestrator
(main session). Labels: LEAN (kernel-checked, standard axioms), PAPER (hand proof written out),
TESTED (computation, range stated), CONJ, NEG (impossibility, with its assumptions), HINT
(orchestrator's unverified idea).

Last update: 2026-12-19 ~22:50 UTC (initial research map; agents A–H being launched).

## 1. Research map (baseline, 2026-12-19)

Notation: N = 2n. Bases = {x ≤ N : odd(x) ≤ N/4}, in columns k, 2k, 4k, … (k odd ≤ N/4), column
length L(k) = ⌊log2(N/k)⌋ + 1 ≥ 3; column 1 = powers of two. Exponents
E(N) = {x ≤ N : odd(x) > N/4} = odd(N/4, N] ∪ 2·odd(N/4, N/2]. A *tile* = signed zero-sum group
of exponents placed on consecutive cells of one column; its *size* (2-adic contribution)
D = Σ i·sᵢxᵢ does not depend on where it starts.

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

### Known impossibility results (NEG; assumptions matter)
- N1: a zero-sum signed group of odd size cannot live in a window of ratio < 2 around one value;
  odd columns need exponents at two scales.
- N2 (density heuristic): interval induction and "scale a solution of [1, N/2] by 2" both fail on
  base density (≈ 23% resp. ≤ 33.5% against the 50% needed); Solution(n) → Solution(n+k) by
  local extension fails (new top numbers have no multiplicative partners).
- N3: with the extra local rule for L = 4 columns the residual is infeasible for n = 19, 35, 51.
- Doubling experiment: rebalancing with the (2|1) exchange only fails at size 4 (needs a triple).
- R3 (above): the pure scheme is exactly critical; n ≡ 1 (mod 4) needs a gadget.

### Outstanding obligations (old program; cheap, being closed)
- Compile `PowerProductsBinary.lean`, run `scripts/check_binary.sh --full`, merge to master.
- Paper of Design L (`paper/` on exp/binary-final), in progress: it is the baseline exposition.

### Unexplored opportunities (the mission's program)
See MISSION.md §5–§12 and the hints below. No one has yet: (i) abstracted tiles and proved a
packing/rearrangement lemma; (ii) found an invariant closed under N → 2N and N → 2N + 2;
(iii) removed the absorber by symmetry; (iv) treated N ≢ 0 (mod 8) and the boundary elements
structurally; (v) looked for a framework outside the binary design since N2.

## 2. Orchestrator hints (HINT: unverified; agents must check before use)

- H1. Exact column counts: c_L(2N) − 2c_L(N) = b_{L−2} − 2b_{L−1} + b_L (second difference of the
  bits). Equivalent shift view: c_{≥L}(2N) = c_{≥L−1}(N), i.e. the columns at 2N are the columns
  at N each one cell longer, plus new columns of length 3 for odd k ∈ (N/4, N/2].
- H2. Any two exponents x, y with d(x) = d(y) = d give an automatic zero-sum quad among their
  children: (2x + d) + (2y − d) = (2x − d) + (2y + d). So 4-tiles are free; the scarce resources
  are odd tiles (half of all columns have length 3). The children of two column-1 singles form a
  4-tile; the children of one single are two singles.
- H3. Short columns force tiles: L = 3, 4, 5 take exactly one tile of that size; flexibility
  starts at L = 8 (4+4 ↔ 3+5), 9 (3+3+3 ↔ 4+5), 10, …. The number of flexible columns is
  ≈ N/2^8, linear in N, while the corrections per doubling are O(log N): a reserve argument
  should make the packing layer robust.
- H4. Opposite orientation of the two children of a tile cancels the inherited contribution:
  D₊ − D₋ = 2δ with δ small. If every parent's children are oppositely oriented, the total
  defect is a signed sum of small even numbers with free signs: balancing may become trivial.
- H5. To make halving exact for every N (not only N ≡ 0 mod 8), enlarge the class of instances:
  exponent sets with arbitrary (half-integer/real) thresholds and abstract column demands, closed
  under the split map; genuine instances are special members. This may also make N → 2N + 2 a
  boundary-free statement.
- H6. Design L may be the "closed form" of what the doubling recursion generates; comparing the
  two could expose which of Design L's components are artifacts.

## 3. Agents (launched 2026-12-19 ~22:55 UTC)

| Agent | Direction (MISSION §) | Branch | Log |
|---|---|---|---|
| A | Local tile rearrangements (§6) | exp/beauty-a | research/beautiful/a/LOG.md |
| B | Global tile inventory (§7) | exp/beauty-b | research/beautiful/b/LOG.md |
| C | Automatic power-of-two balance (§8) | exp/beauty-c | research/beautiful/c/LOG.md |
| D | Strong induction, finite states (§9) | exp/beauty-d | research/beautiful/d/LOG.md |
| E | Alternative representations (§10) | exp/beauty-e | research/beautiful/e/LOG.md |
| F | Structural impossibility (§11) | exp/beauty-f | research/beautiful/f/LOG.md |
| G | Simplification of Design L (§12) | exp/beauty-g | research/beautiful/g/LOG.md |
| H | Exposition and independent review (§13, cut off) | exp/beauty-h | research/beautiful/h/LOG.md |

Each agent keeps `research/beautiful/<x>/SUMMARY.md` (continuously updated findings).

## 4. Candidate proofs and scorecard

| Candidate | Tier | Score | Correctness confidence | Formalization |
|---|---|---|---|---|
| W1 (master) | D | – | LEAN | complete |
| Design L (binary, explicit) | C | – | LEAN (n ≥ 4096) | complete for n ≥ 4096 |
| Doubling recursion (S1–S3 + repairs) | ? (target A/S) | – | partial: S1, S2 LEAN; rest TESTED | Split.lean only |

## 5. Findings log (newest last)

(none yet)

## 6. Next steps for the orchestrator

1. Collect first-round summaries; exchange established discoveries between agents (MISSION §4).
2. Close the old obligations when the certificate build finishes (section 1).
3. Ask the owner for the missing end of the mission text (section 13 onward).
