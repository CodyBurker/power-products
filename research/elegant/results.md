# Results (exploratory line `exp/elegant-proof`)

Labels: LEAN (kernel-checked scratch file, standard axioms only), PAPER (proved here, not in
Lean), TESTED (computation, range given), NEG (negative / obstruction result).

## R1. Exact count of the binary base set — PAPER, TESTED n ≤ 3999

For N = 2n let B₀ = {x ≤ N : odd(x) ≤ N/4} (odd(x) = x / 2^{v₂(x)}). Then
|B₀| = n + δ with δ = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4).

*Proof.* The complement E₀ = {x : odd(x) > N/4} consists of the odd y ∈ (N/4, N] and the 2y with
y odd in (N/4, N/2] (4y > N). With O(z) = #{odd m ≤ z} = ⌊(⌊z⌋ + 1)/2⌋,
|E₀| = O(2n) + O(n) − 2·O(n/2) = n + ⌈n/2⌉ − 2⌈⌊n/2⌋/2⌉, which is n, n+1, n−1, n for
n ≡ 0, 1, 2, 3 (mod 4) by direct evaluation on n = 4m + r. ∎ (`count_check.py`)

## R2. Column (binary design) lemma — LEAN

`research/elegant/Binary.lean`, `column_design_balanced`: with bases written k·2^i, if for every
k ≠ 1 the exponent sums attached to k agree on both sides and Σ i·e agrees, the products agree.
Axioms: propext, Classical.choice, Quot.sound. (Uses no primality, no factorisation.)
`prodPow_mul_split` handles the extra base 3j of the n ≡ 1 (mod 4) fix.

## R3. The binary scheme is rigid — PAPER

Under the column zero-sum rule (Z), a column with L ≤ 2 cells carries no base, every column with
L ≥ 3 can. Hence for n ≡ 0, 3 (mod 4) the bases are exactly B₀, for n ≡ 2 they are B₀ minus one
cell of column 1 or of a column with L ≥ 4, and for n ≡ 1 (mod 4) the pure scheme is impossible
(|B₀| = n − 1 is the maximum); one extra base coupled through the prime 3 fixes it
(`ideas.md` §1). The scheme is *exactly critical*: base density exactly 1/2.

## R4. Local rule for the columns with L = 3 — PAPER

For odd k ∈ (N/8, N/4]: (2k−1) + (2k+3) = 4k+2 if k ≡ 1 (mod 4), (2k−3) + (2k+1) = 4k−2 if
k ≡ 3 (mod 4). Exponents used: all odd numbers of (N/4, N/2] (≡ 1,5 mod 8 → k ≡ 1; ≡ 3,7 → k ≡ 3)
and the numbers ≡ 6, 10 (mod 16) in (N/2, N], each exactly once, up to O(1) boundary columns.
2-adic defect of the triple at positions (0,1,2) arranged as (b, −(a+b), a): a − b = ±4.
The tops of the columns with L ≥ 4 are exactly the multiples of 8 in (N/2, N]; L = 4 iff the top
is ≡ 8 (mod 16). (`binary_residual.py`, `local_rule`.)

## R5. Binary designs exist — TESTED

`binary_residual.py` (L = 3 local rule + CP-SAT for the zero-sum partition of the rest +
local search for the 2-adic balance, then an exact big-integer check of the products):
solutions for **every n in [8, 67] except n = 9** (n = 9: no 3j candidate; n ≤ 7 too small),
all verified by big-integer evaluation. Run to n = 400 in progress (`data/binary_residual_3_400.log`);
CP-SAT starts to time out (status UNKNOWN, 30 s) around n = 68, which is a solver limit, not an
infeasibility. A pure CP-SAT model of the whole design (`binary_cpsat.py`) confirms n = 3, 4, 8,
10–24, 27; n = 6, 7 are infeasible in the binary scheme.

## R6. Universal identities — LEAN (3 identities), PAPER (classification)

LEAN (`Binary.lean`): `gp_ap_balanced` x^{t+2d}(r³x)^{t+d} = (rx)^{t+3d}(r²x)^t;
`parallelogram_balanced` (x, a+pδ), (x r^{p+q}, a+qδ) vs (x r^p, a), (x r^q, a+(p+q)δ);
`triple_balanced` x^{βe}(x r^{α+β})^{αe} = (x r^α)^{(α+β)e}. Axioms: propext only.
PAPER: every universal 4-gadget on a geometric progression x r^{0,1,2,3} with signs (+,−,−,+) has
AP exponents in the twisted order (the solution space of Σf = 0, Σ i f = 0 is 2-dimensional and
the AP family fills it); the other sign patterns give the families (c+2d, 2c+3d, c, d) for
(−,+,−,−) and (2d−c, 2c−3d, c, d) for (−,−,+,−).

## R7. Binary designs from explicit families + a small repair window — TESTED

`binary_families.py`: L = 3 local triples, double 5-gadgets, double 7-gadgets, 6-groups,
domino 4-blocks (all explicit, `proof_draft.md` §3), then a randomized repair (CP-SAT fallback)
on a window of leftover elements, then the 2-adic balance by local search. Every solution is
checked: permutation of 1..2n, all column sums zero (with the 3j fix), 2-adic sum zero; for
n ≤ 400 also by big-integer evaluation of both products.
Sweep n = 10..1500 (`data/families_10_1500.log`, seed 0): ≈ 97–98% solved at the first seed;
the failures are repair timeouts and are retried with other seeds (`data/families_retry.log`).
Window size grows slowly (34 at n = 34, about 60–110 for n ≈ 500–1500). What remains in it is
boundary material (both ends of the L = 3 range, ends of the family runs), an odd leftover 5- or
7-group, and L = 4 columns whose blocks are short.

Double 7-gadget (PAPER, checked in code): with v = 16m + 2 = 4x + 16 − 2y,
   {y, y+4, v | x, x+2, x+8, x+10}  and  {y+2, y+6, v+12 | x+4, x+6, x+12, x+14};
x_j = x₀ + 16j, m_j = m₀ + j, y_j = y₀ + 24j tile an 8-odd run, 4-odd runs spaced 24 apart and a
run of consecutive V elements.

## R8. Cheap Lean certificates from binary designs — LEAN

`emit_lean.py` turns a binary design into a column-grouped list `cols : List Col` and the theorem
`certified_binary_n : Nonempty (Solution n)` with `eqProd := designOK_balanced cols (by decide)`
(linear column sums and Σ i·e only) and `valid := isPermOfRange_of_fastPermCheck (by decide)`.
For n ≡ 1 (mod 4) the extra base 3j sits on the lhs and `designOK1_balanced` checks the columns
3 and j with a ghost exponent (`gx`) plus `count 3 = count j = 1` (`Binary.lean`, LEAN).
Checked (whole file incl. imports, single core): n = 1000: 4 s, 1001: 5 s, 8000: 27 s, 8461: 32 s,
axioms [propext, Classical.choice, Quot.sound]. Profile at n = 8461 before tuning: kernel type
checking 12 s, `decide` elaboration 8.6 s, code generation ~10 s; `decide +kernel` and
`noncomputable def` remove most of the latter two.

## Negative results / obstructions

**N1 (PAPER).** A zero-sum signed group of odd size whose elements lie in a window of ratio < 2
around one value is impossible (|P|·t ≈ |M|·t forces |P| = |M|). Columns of odd length L ≥ 5 in
the binary design therefore need exponents at two scales (ratio about 3/2, or two elements of
(N/4, N/2] summing to about the top). Since the L = 3 rule uses (N/4, N/2] exactly, the odd
columns force non-local "ratio 3/2" exchanges. Explicit check: the natural local exchange between
an L = 5 column (top t) and the L = 4 column with top 3t/2 is impossible for every choice of
offsets (parity argument; see `proof_draft.md` §4).

**N2 (PAPER, density heuristic).** Interval induction ((M, 2M] solved on its own) and doubling
induction (scale a homogeneous solution of [1, N/2] by 2 and solve the odd numbers separately)
both fail on base density: ≈ 23% resp. ≤ 33.5% of the numbers can be bases in column gadgets with
7-smooth rows, against 50% needed. Local extension Solution(n) → Solution(n+k) fails because the
new top numbers have no multiplicative partners among themselves.

**N3 (TESTED).** With the additional local rule for L = 4 columns (AP {t±1, t±3}) the residual
becomes infeasible for n = 19, 35, 51 (n ≡ 3 mod 16); without it, feasible. So L = 4 columns must
sometimes take non-local exponents near the boundary.
