# CONJECTURES — plausible but unproven statements, with tested ranges

Status CONJECTURE unless marked; when one is proved it moves to DISCOVERIES.md, when refuted to
OBSTRUCTIONS.md (with the counterexample).

## Orchestrator hints of 2026-12-19 (unverified when written; Agent F is checking them)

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


Status after Agent F's check (2026-12-19): H1, H2, H4 confirmed (H4 under the placement
assumption "children keep the parent's relative positions"); H3 corrected (see DISCOVERIES F5).
H5, H6 open.

- H7 (orchestrator, CONJECTURE). The cell 1 = 2^0 of column 1 has position 0, hence weight 0 in
  the 2-adic defect, and 1^b = 1: it is a free slot for one arbitrary exponent, or 1 itself can
  serve as an exponent. This may be the natural reason behind the residues n ≡ 0, 2, 3.
- H8 (orchestrator, CONJECTURE). Runs are split-invariant: the children of a run of consecutive
  odd numbers form a run of consecutive odd numbers twice as long (likewise step-4 runs of
  numbers ≡ 2 mod 4); four consecutive run terms form a zero-sum quad; the boundary elements of
  F2 sit at the ends of the three intervals of E. Candidate invariant: free run material at the
  interval ends, re-cuttable, doubling in length each generation, absorbs the O(1) boundary
  corrections.

## From the agents (newest last)

(none yet)


## After round 1 (2026-12-19; see SYNTHESIS_1.md)
- H5 answered (Agent D): generalised instances = arbitrary staircases; the split is an exact
  self-map of that class. H7 confirmed in the frame (cell 1 is the free slot; for n ≡ 2 the
  number 1 is an exponent). H8 confirmed as far as stated (D-ends, dominoes).
- K1 (orchestrator, PAPER sketch, unchecked): Ladder and Balance lemmas of SYNTHESIS_1 §2.
- K2 (orchestrator, CONJECTURE): explicit tiling of E by triples s + v = b, off-by-2 fives,
  domino quads and a ladder with (p, q) in B's polytope, for every n ≥ n₀ in all four classes
  (open problem O1).
- K3 (orchestrator, CONJECTURE): Q(n) = "tiling with margin and ladder" satisfies
  Q(n) ⇒ Q(2n) ∧ Q(2n+1) with a bounded re-tiling at the chain ends (open problem O2).
- K4 (Agent F, CONJECTURE): T8's class n ≡ 3 (mod 16) and the old N3 failure are one mechanism.
- K5 (Agent E, CONJECTURE): a number is forced to be an exponent in every solution iff it has a
  prime factor > N/3 (TESTED n = 6, 7).
