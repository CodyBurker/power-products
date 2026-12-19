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


## From the agents (newest last)

(none yet)
