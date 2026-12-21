# RESEARCH LOG

Append-only, chronological. One entry per meaningful iteration. Newest at the bottom.

## 2026-12-05 — Environment and validation of the supplied materials

- **Objective.** Reproducible Lean environment; confirm the supplied files are sound.
- **Approach.** Lean 4.36.0 via elan, Lake project rooted at the unmodified `PowerProducts.lean`,
  Mathlib pinned at `v4.36.0` (prebuilt cache). `scripts/check.sh` added.
- **Results.** Spec compiles with no errors or warnings. `#print axioms` on `certified_n_3..6`:
  "does not depend on any axioms". The Python certifier runs and its output verifies for
  n = 3..6 (n = 3..10 on the other agent's run, 124 s for n = 10: plain backtracking does not scale).
- **Lean status.** n = 3..6 PROVEN. Nothing else.
- **Commits.** `af50221`, `800b6ef`.

## 2026-12-05 — Plan review and prime-free reformulation

- **Objective.** Decide where effort should go before spending any.
- **Findings.** Friedman's page: solutions for n = 3..22, counts for n = 3..9, no proof (2000).
  Several published solutions use only 5-smooth bases.
- **Hypothesis H1 (CONJECTURED useful; sufficiency is elementary algebra, not yet in Lean).**
  Group bases by their part m coprime to 6. If signed exponents sum to zero within every class
  m > 1, and the 2-adic and 3-adic weighted sums vanish globally, the two products are equal.
  This turns the conjecture into a Skolem/Langford-type design problem with no primes in it.
- **Decision.** Owner adopted the revised step order in `research/plan_review.md`.
- **Lessons.** Counterexample search and the prime-factorization equivalence are poor value;
  local extension n → n+k cannot work without global re-pairing.
- **Commits.** `4e70b7e`.
- **Next.** Steps 0a–0c and 1 in `PROGRESS.md`.

## 2026-12-05 — Step 1: CP-SAT sweeps (direct model and H1 model)

- **Objective.** Existence of solutions for a long range of n; test hypothesis H1 (class zero-sum).
- **Approach.** `scripts/search.py` (direct model: pairing booleans, one balance constraint per
  prime) and `scripts/search_h1.py` (bases restricted to class 1 or classes m with 3m <= N;
  per-class signed exponent sum 0; global 2-adic and 3-adic balance).
  Pruning used in the direct model (elementary, not yet in Lean): a prime p > N/2 cannot be a
  base; for a prime N/3 < p <= N/2 neither p nor 2p can be a base (c_p + c_2p = 0 would force
  equal exponents).
- **Results.** Direct model: solutions for n = 3..32 (`data/solutions.json`), but time grows fast
  (n = 31: 36 s, n = 32: 58 s); sweep stopped. Its solutions do not respect H1 (classes 5, 7, 35
  interact). H1 model: **an H1 solution exists for every n = 3..40** (`data/solutions_h1.json`),
  0–32 s each. All solutions pass `scripts/verify.py` (stdlib only, exact arithmetic).
- **Status.** n = 3..40 COMPUTATIONALLY VERIFIED. H1-solvability for all n: CONJECTURED, now with
  evidence for n <= 40.
- **Lesson.** Both CP-SAT models use n^2 pairing booleans and will not reach n ~ 150. Large n
  needs a constructive heuristic; that heuristic is also the candidate construction for step 3.

## 2026-12-05 — Lean basic library (Phase 1 essentials)

- **Objective.** The lemmas any symbolic-n proof needs, independent of the construction chosen.
- **Results (PROVEN, `PowerProducts/Basic.lean`, axioms: propext/Classical.choice/Quot.sound).**
  `prodPow_eq_prod`, `prodPow_append`, `prodPow_perm`, `flattenPairs_append`,
  `length_flattenPairs`, `mem_flattenPairs`, `flattenPairs_perm`,
  `isPermOfRange_iff : isPermOfRange xs m = true ↔ xs.Perm (List.range' 1 m)`,
  `Solution.perm/nodup/mem_iff/length`, constructors `Solution.ofPerm`, `Solution.swap`.
- **Notes.** Done by a sub-agent on branch `lean/basic-lemmas` (merged). Name theorems inside
  `namespace PowerProducts` without `_root_`: `check.sh` derives audit names from the namespace.
- **Commits.** `9296aaa` (branch), merged into master.

## 2026-12-05 — Step 3 groundwork: counting for structured constructions

All statements here are elementary arguments written down by hand: CONJECTURED until checked.

- **T3 base scheme (counting works).** For m coprime to 6, m >= 5, take base triples
  {m,2m,3m} if 3m <= N, {4m,6m,9m} if 9m <= N, {8m,12m,18m} if 18m <= N. Asymptotically
  N/3 + N/9 + N/18 = N/2 bases. Exact check for n <= 1000: n - |T3 bases| is always in [3, 13],
  which the 3-smooth numbers (class 1, no zero-sum needed) can always top up
  (`research/scratch/t3_schur_greedy.py`). Whether the exponents can then be assigned (Schur
  triple a + b = c per base triple, plus global 2/3 balance) is being tested with CP-SAT
  (`research/scratch/t3_cpsat.py`). A naive greedy Schur partition fails for most n — that only
  says the greedy is weak.
- **AP gadget (algebraic identity, valid for every s, a, d):**
  s^a · (8s)^(a−d) = (2s)^(a+d) · (4s)^(a−2d). Four bases in a doubling chain, four exponents
  in arithmetic progression {a−2d, a−d, a, a+d}; balanced by itself. Same for chains with ratio 3
  or 6. Equal-difference pairs (x, x+d), (y, y+d) also give per-class zero sums.
- **Negative (counting): fully self-balanced gadgets cannot cover [1, N].** If every class must
  balance its own 2- and 3-exponents, classes m in (N/8, N/3] cannot host a base (their 3-smooth
  multiples {1,2,3,4,6} admit no relation with distinct exponent magnitudes), so about
  19N/72 + 5N/18 ≈ 0.542 N numbers are forced to be exponents, more than N/2. Hence the 2-adic and
  3-adic balance must be global (across classes), as in H1. Recorded in failed approaches.

## 2026-12-05 — T3 with Schur triples: works for small n, DISPROVEN for large n (counting)

- **Experiments.** `research/scratch/t3_cpsat.py triple 3 40`: a T3 solution with a Schur triple
  per base triple and global 2/3 balance exists for every n = 3..40 except n = 37 (timeout, not
  infeasible). `research/scratch/t3_schur_cpsat.py` (exact cover of the exponent set by Schur
  triples, class-1 bases free): feasible n = 37, 60; **INFEASIBLE n = 100, 150, 200, 300**
  (CP-SAT proves it in < 1 s).
- **Reason (paper argument).** A Schur triple a + b = c ≤ N has at most two elements above N/2.
  T3 has about n/3 triples but leaves ≈ 0.75 n exponents above N/2 (n = 300: 225 > 2·97 + 2d).
  So the per-triple version fails for all large n. **Lesson: the shape must let large exponents
  cancel among themselves** — groups of 4+ elements such as {x, x+d, y, y+d}, which can all be
  large. Per-class zero sums in T3 (classes m ≤ N/9 have 6 or 9 bases) have capacity ≈ 23N/54 ≈
  0.43 N for large exponents against ≈ 0.375 N needed, so per-class T3 is not ruled out.
- **Candidate next shape (T5, counting only).** m ≤ N/6: {m,2m,3m,4m,6m}; N/6 < m ≤ N/4:
  {m,2m,3m,4m}; N/4 < m ≤ N/3: {m,2m,3m}; plus {8m,9m,12m} for m ≤ N/36. Asymptotically
  5N/18 + N/9 + N/12 + N/36 = N/2 bases; groups of 4 and 5 can be all large.

## 2026-12-05 — Cube gadgets (key structural finding)

- **Result.** A multiplicative 3-cube of bases paired corner-by-corner with an additive 3-cube of
  exponents, sides by corner parity, is always balanced (`research/cube_gadgets.md`: two-line
  proof via alternating sums killing degree ≤ 2 polynomials; 2000/2000 random numeric checks).
- **Consequence.** The conjecture reduces (up to bounded exceptions) to a *covering problem*:
  split 1..2n into multiplicative 3-cubes (bases) and additive 3-cubes (exponents). No prime
  factorisation and no global balance condition remain. Additive cubes are easy (any 8
  consecutive AP terms). The open part is covering the base side with multiplicative cubes with
  exact counts.
- **Lean status.** PROVEN: `cube_balanced`, `prodPow_flatMap_balanced` in `PowerProducts/Cube.lean` (sub-agent, branch `lean/cube-gadget`, merged).
- **Next.** (1) Lean proof of `cube_balanced`. (2) Computational search for cube coverings of
  1..2n (exact cover), to test the covering conjecture and look for a uniform pattern.

## 2026-12-05 — Covering conjecture: how far do column-pure cube covers reach?

- **Question.** Twin-column cubes need each base column's cells to be packed by parallelograms
  {s1,s2,s3,s4} (s1·s4 = s2·s3). Upper bound on the base cells this can cover, vs N/2 needed.
- **Rows = 3-smooth (columns coprime to 6).** Exact packing: 0.347 N (N = 600), 0.380 N
  (N = 2000), 0.384 N (N = 3000). **Far short of 0.5 N** — so cube covers built from 2,3-rows alone
  cannot work. Prime columns in (N/6, N/3] can never hold cube bases (their multiples
  {p,2p,3p,4p} contain no parallelogram), and the columns m ≤ N/6 waste too many cells.
- **Rows = P-smooth (columns P-rough), N = 3000** (`research/scratch/parallelogram_cover_p.py`,
  CP-SAT packing per column type): P = 5: 0.473 N; **P = 7: 0.500 N**; P = 11: 0.489 N;
  P = 13: 0.484 N. P = 7 is borderline. Still only an upper bound: it ignores the twin-column
  pairing, exact counts and the exponent side.
- **Status.** Column-pure covers with 3-smooth rows: DISPROVEN (computational bound, n ≤ 1500;
  asymptotics not proven). With 7-smooth rows: open, borderline. Mixed shapes (cubes + H1-style
  gadgets, or cross-column cubes) likely needed.
- **Follow-up, N = 12000.** P = 7: **0.537 N** (bound grows with N: 0.500 → 0.537); P = 5: 0.495 N.
  So column-pure cube covers with 7-smooth rows have slack for large N. Next: build an actual
  cover (pair columns, pack parallelograms, partition the complement into additive cubes,
  repair a small exceptional set with CP-SAT) and measure the exceptional set's size.

## 2026-12-05 — Cube construction works for large n (n = 2000..3400 sampled)

- **Tool.** `scripts/cube_construct.py`: 7-rough columns paired in order of size; each
  parallelogram of the smaller column's 7-smooth row set (max packing, CP-SAT) times the column
  pair is a base cube; the rest (minus a reserve of small 3-smooth numbers) is split greedily
  into additive cubes; base and exponent cubes are paired one-to-one; the leftover (reserve as
  bases + equally many leftover exponents) is solved by a 2-equation CP-SAT model (primes 2, 3).
- **Results.** n = 2000, 2200, …, 3400: full solutions, verified by `scripts/verify.py`
  (exact prime-exponent comparison). ≈ 99% of all numbers lie in cube gadgets
  (n = 3400: 423 cube pairs = 6768 numbers, leftover 32). n = 1600, 1800 fail: the base side
  yields too few cubes there (leftover 64–96 needs more bases than the reserve holds).
- **Parity lesson.** Leftover exponents are nearly equal (the top of 1..2n), so the reserve's
  total 2-adic and 3-adic valuations must be even, or balance is impossible (first attempt failed
  for exactly this reason: total v2 = 29).
- **Meaning for the proof.** Strong evidence for the covering conjecture with a *bounded*
  exceptional part (32 numbers) for large n. A proof would need (a) a uniform description of the
  base cubes and exponent cubes and (b) a uniform solution of the exceptional part.

## 2026-12-05 — Asymptotic base capacity of column-pure cube covers (partial)

- **Exact form.** x = (7-smooth row) · (7-rough column k) uniquely, so the base capacity of
  column-pure covers is N − Σ_k loss(N // k), with loss(X) = cells of the 7-smooth set R_X left
  uncovered by the best parallelogram packing. As N → ∞ the fraction tends to
  1 − (48/210)·c, c = Σ_X loss(X)/(X(X+1)); cube covers reach N/2 asymptotically iff c < 2.1875.
  (Adjacent-column mismatch and odd column counts cost O(√N · polylog N), negligible.)
- **Numbers** (`research/scratch/capacity_limit.py`, exact CP-SAT packings): partial sums
  c(≤10) = 1.6805, c(≤30) = 1.8131, c(≤100) = 1.8708, c(≤300) = 1.8859 → capacity
  0.616, 0.586, 0.572, **0.569** (tail X > 300 not included). loss(X) = 2 for every checked
  X from 10 to 300 (|R_300| = 82).
- **Tail.** The crude bound loss ≤ |R_X| is too weak (gives 0.4445). If loss(X) ≤ L for all
  X > X₀ (as the data suggest, L = 2), the tail is ≤ L/X₀ = 0.007 and the limit is ≈ 0.568 —
  comfortably above 0.5. A bounded-loss packing lemma would make this rigorous (CONJECTURED).

## 2026-12-05 — Lean certificates for large n are cheap (merged `lean/cube-certificates`)

- `scripts/cube_lean.py N` turns one cube construction into `certified_n_N : Nonempty (Solution N)`.
  Gadget products are never evaluated: `prodPow_cubesLhs_eq` proves any gadget list balanced from
  `cube_balanced`; only the small repaired part is checked by `decide`. The permutation check uses
  a bitmask (`fastPermCheck`, soundness lemma `isPermOfRange_of_fastPermCheck`), linear in n.
- Kernel time ≈ 1.6 s + 0.6 s per 1000 n (n = 10000: 7.8 s). The bottleneck is now the Python
  construction (n = 10000 needs `--reserve 24`; n = 20000 ran out of memory).
- Consequence: every n for which the construction succeeds can be PROVEN at ~seconds per n.
  Generated files must use `noncomputable def` and chunked list literals (recursion depth).

## 2026-12-05 — Contiguous Lean range n = 3..85; stored solutions certified directly

- Direct kernel checking of a stored solution (full lhs/rhs, `decide +kernel` on `prodPow`,
  bitmask permutation check) costs ~0.1–0.5 s per n for n ≤ 260, so no structured certificate or
  rerun is needed in this range. `scripts/stored_lean.py` regenerates
  `PowerProducts/Certificates/Stored/*.lean` (10 n per file) and `Range.lean` with
  `solution_of_le_M` for the largest contiguous M. Build of 207 certificates: ~40 s.
- **PROVEN: the conjecture holds for 3 ≤ n ≤ 85** (`solution_of_le_85`). The bound is set by
  n = 86 (no solution yet; claimed by another agent on `exp/n86-diagnosis`). After new solutions
  land, rerun `scripts/stored_lean.py` and `scripts/check.sh`.
- `scripts/retry_failed.sh` retries unsolved n with other reserves (176, 206, 207 solved so far).

## 2026-12-05 — Column-1 3-cubes close the small-n shortage

- For n ≲ 1800 the column-pair base cubes run short and the CP-SAT repair had to handle
  150–190 numbers (failures from n ≈ 260 on). New option `--col1 C` (default 40) of
  `scripts/cube_construct.py`: when the base side is short, also pack multiplicative 3-cubes
  P ∪ zP inside column 1 (the 7-smooth numbers ≤ N), keeping the C smallest 3-smooth numbers
  (and the reserve) out of them.
- Effect: n = 262–264 leftover 190 → 60 (all solved, ~21 s); n = 300: 56; n = 600, 1000, 1600,
  2000: leftover 32 (the fixed reserve). n = 1600 previously failed. Not used when the base
  side is not short (enumeration explodes for large N: 677k candidate cubes at N = 4000).
- `cube_lean.py` (structured certificates) still calls `construct_parts` with col1 = 0, since
  its `cube_params` assumes two-column cubes; stored solutions are certified by
  `stored_lean.py`, which needs no structure.

## 2026-12-05 — Translation-invariant exceptional gadgets; congruence invariants of additive cubes

- **Fixed gadgets (COMPUTATIONALLY VERIFIED, symbolic in e₀).** For r = 1 and r = 4..12 there
  are bases b_1..b_r (distinct 7-smooth, ≤ 25) and sides such that the pairs (b_i, e₀ + d_i),
  with {d_i} = {0, …, r−1}, are balanced for EVERY e₀ (both coefficients of the affine
  log-imbalance vanish). Examples: r = 4: 8^(e+1) = 1^(e+2)·2^(e+3)·4^e;
  r = 5: 4^(e+3)·9^(e+1) = 2^(e+4)·3^e·6^(e+2). r = 2, 3 are impossible.
  (`research/scratch/fixed_gadget.py`.) Since 5..12 covers every residue mod 8, the
  exceptional part of a cube cover could be ONE fixed gadget whose exponents are any run of r
  consecutive integers — uniform in n, provable once in Lean.
- **Congruence invariants of additive cubes (PROVEN by the Smith form computation in
  `research/scratch/cube_invariants.py`, for residue counts mod m ≤ 16, m = 9, 12).** A set
  that is a disjoint union of additive 3-cubes satisfies |S| ≡ 0 (mod 8), #odd(S) ≡ 0 (mod 4),
  ΣS ≡ 0 (mod 4); no other residue-count conditions mod m for those m. (Direct reason: a cube's
  parity pattern is affine on {0,1}³, so it has 0, 4 or 8 odd points; the sum is 8e + 4(α+β+γ).)
- **Negative (for now): exact exponent covers with a fixed gadget.** `research/scratch/
  uniform_construct.py` (construct2) takes the usual base cubes, the fixed gadget's bases, greedy
  exponent cubes below N − W, and asks CP-SAT for an exact cover of the rest by additive cubes
  plus one admissible run. For n = 2002..2007 it fails: INFEASIBLE even with the invariants
  met and essentially all cubes allowed (n = 2006, W = 100: |U| = 86, 96k candidate cubes).
  So the top window of the exponent set carries a further obstruction not visible mod m; or the
  greedy part fixes too much. Unresolved. The flexible CP-SAT repair (16 small bases, 16 free
  exponents) remains the working method.

## 2026-12-05 — PROVEN: the conjecture holds for 3 ≤ n ≤ 400 (`solution_of_le_400`)

- All n = 41..400 now have stored, verified solutions (cube construction with column-1 cubes and
  retries; n = 86 from the H1 CP-SAT model, found by the agent on `exp/n86-diagnosis`, copied to
  `data/other_solutions/`). `scripts/stored_lean.py --max 400` + `lake build`: 359 certificates
  in ~40 s; `scripts/check.sh` passes; axioms: propext, Classical.choice, Quot.sound.

## 2026-12-05 — A uniform base side: greedy infinite tiling of the 7-smooth numbers

- **Rule** (`research/scratch/greedy_tiling.py`). Go through the 7-smooth numbers in increasing
  order; the smallest uncovered s gets the multiplicative parallelogram {s, b, c, bc/s} of
  uncovered 7-smooth numbers with the smallest maximum. This defines ONE tiling 𝒯 of all 7-smooth
  numbers (the choice for s only looks at numbers ≤ 50 s), independent of N.
- **Computed (to 10⁶):** the greedy never gets stuck; the only block with ratio > 4 is
  {1, 2, 3, 6}; the median ratio max/min is 1.07.
- **Base rule.** For a bound A, cell s·k (k 7-rough) is a base iff max(tile(s))·k ≤ A. Then every
  column holds whole tiles, so every base is in a parallelogram gadget. Every row s has a single
  interval of exponents k ∈ (A/max(tile(s)), A/s], and all such cells lie in (A/ratio, A].
- **Capacity (exact count, single-column gadgets):** 0.5280 N (N = 1000), 0.5320 (2000), 0.5300
  (4000), 0.5340 (8000), 0.5323 (16000), 0.5319 (32000 .. 10⁶). Asymptotic constant
  c = 2.048 → 0.5319. So **an explicit, solver-free base rule has margin ≥ 0.028 N for every
  sampled N ≥ 1000** (not yet proven for all N; needs the tiling for all smooth numbers).
- Remaining for a uniform construction: (i) cubes from tiles (pair columns sharing a tile, or
  two same-shape tiles in one column), or single-column gadgets with the global ℤ⁴ balance;
  (ii) the exponent side = (A, N] ∪ row intervals, see "Refined architecture" in
  `research/cube_gadgets.md`; (iii) an explicit description of 𝒯 provable in Lean (e.g. a
  lattice tiling of ℤ⁴ with boundary layers), since a greedy is not provable for all N.

## 2026-12-05 — Tiling-based construction: explicit base side works for n = 4000..10000

- `research/scratch/tiling_construct.py`: base cubes come ONLY from the greedy tiling rule
  (no packing solver). For each tile, consecutive admissible columns pair into cubes P × {k, k′};
  leftover (tile, column) pairs of the same shape (t′ = w·t) pair into cubes in any columns.
  A is the smallest bound giving K = (n − r)/8 cubes. The reserve consists of the whole column-1
  tiles touching the smallest 3-smooth numbers, so their multiples of 5 and 7 come in
  balanceable groups (a lone 5 or 7 multiple cannot balance nearly equal exponents). The
  exponent side is unchanged (greedy additive cubes + 2..4-prime CP-SAT repair).
- **Results (all verified exactly):** n = 4000, 5000..5007, 6000, 7000, 8000, 9000, 10000 solved
  (A ≈ 0.965–0.99 N, leftover 48–64, 2–160 s). n = 3000: base short (368/371 cubes; pairing
  losses ≈ number of tile shapes). Failures at n = 12500, 15000 come from the exponent side
  (greedy 0–1 cube short or repair timeout), not from the bases.
- **Meaning.** The base side of a uniform construction can be an explicit rule with margin from
  N ≈ 8000 on. What remains non-uniform is the exponent side (greedy + repair) and the
  provability of the tiling for all smooth numbers.
- **Follow-up (same day): fails above n = 10000.** Sample n = 12500, 15000, …, 30000 (step 2500):
  all fail on the exponent side. Greedy additive cubes fall 0–5 cubes short, and the shortfall
  grows with n (5 at n = 30000), so the CP-SAT repair (reserves 24..64) cannot balance. The base
  side always met its target. The greedy exponent step, not the tiling, is the bottleneck at large n.

## 2026-12-05 (night) — PROVEN for 3 ≤ n ≤ 1000; 4-AP exponent rule

- Contiguous cube-construction sweep 401..1000 finished (n = 408 needed the retry script with a
  different reserve). `scripts/stored_lean.py --max 1000` → 959 stored certificates in 97 files;
  full `lake build` 6 min 12 s (4 cores); `scripts/check.sh` passes.
  **`solution_of_le_1000` is PROVEN** (axioms: propext, Classical.choice, Quot.sound).
- Exponent side of the tiling construction: replaced the greedy additive-cube search by
  equal-difference 4-APs (two disjoint 4-APs with the same difference form an additive cube),
  with hard elements (isolated 7-smooth exponents, top numbers) paired first with a common
  difference, and a parity preference for the rest. Details and measurements in
  `research/cube_gadgets.md`, "Exponent side by equal-difference 4-APs". n = 12500, which failed
  before (5 cubes short), now succeeds (all 1559 cubes, leftover 28). Larger n being rerun.
- **Rerun of the tiling construction with the 4-AP exponent rule** (n = 12500..30000, step 2500,
  first version without restarts): solved n = 12500, 15000, 17500, 27500 (all verified exactly;
  before: all failed). n = 20000, 22500, 25000, 30000 still fail, but now mostly in the final
  repair: at n = 20000 with reserve 32 the greedy delivers all 2496 exponent cubes and the
  32 leftover exponents cannot be matched to the 32 reserve bases (CP-SAT, no solution in 600 s).
  So the bottleneck moved from the cube cover to the small final balancing step. Next ideas:
  try several greedy variants (different leftover sets; now in the script), or make the leftover
  an interval so a translation-invariant gadget closes it without a solver.
- **3-smooth reserve (`KEEP3`) closes the repair.** With the 4-AP exponent rule (hard elements
  paired first) the whole-tile reserve is no longer needed: keep only 3-smooth numbers as the
  reserve (the other cells of their tiles go to the exponent side), so the final repair balances
  only the primes 2 and 3. Results (verified exactly, `research/scratch/tiling_construct.py`
  with `KEEP3[0] = True`, reserve 24–28): **n = 20000 (150 s), 22500 (1627 s), 30000 (2227 s)
  solved**; n = 25000 hit the 3000 s limit (CPU shared with the sweep). So the tiling base rule
  + 4-AP exponent rule + 2-prime repair works on every tested n from 12500 to 30000 except 25000
  (not yet finished). The only solver left is the 2-prime repair on ~24–28 numbers.

## 2026-12-05 (night) — Square architecture: one global ℤ⁴ balance instead of cubes

- **Idea.** A single-column square gadget (tile s, su, sv, suv in column k, exponents
  e, e+p, e+q, e+p+q) has imbalance w = p·vec(v) + q·vec(u) ∈ ℤ⁴, independent of k and e. So
  gadgets need not be paired into cubes; only the sum of all w (plus the reserve pairs) must be 0.
  Exponent squares: any two disjoint pairs with the same difference. Under the tiling rule every
  7-rough number in (A/6, N] is an exponent, so sorted consecutive pairing of E uses differences
  ≤ 10 (Jacobsthal j(210) = 10).
- **Lean (PROVEN, propext only):** `PowerProducts/Square.lean`: `square_defect`
  (prodPow L · b^p c^q = prodPow R · d^(p+q)), `prodPow_append_defect`,
  `prodPow_flatMap_defect`, `balanced_of_defect`; the cube is recovered as two squares.
- **Prototype** `research/scratch/square_construct.py` (greedy orientation + final CP-SAT on the
  last 48 gadgets and a 7-smooth reserve of ~24): **every n tried is solved and verified**:
  n = 100..1900 (step 100), 2000..2015, 5000, each in 0.1–14 s (the cube construction needed
  minutes and failed often). A 3-smooth reserve hits a parity obstruction (n = 2002 infeasible).
- **Meaning.** The construction now has three explicit-ish pieces: tiling (base side), sorted
  pairing (exponent side, explicit), and a single 4-dimensional balancing problem. The proof
  blueprint and the open lemmas are in `research/square_architecture.md`; OPEN_QUESTIONS #00.

## 2026-12-05 (night) — A provable base tiling: T0 background + finite exact patch

- **Observation.** Capacity is decided by the small smooth numbers: the 1/s-mass of the 7-smooth
  numbers above 1000 is ≈ 0.023 of 4.375. So a provable tiling can be "trivial background +
  finite computer-found patch".
- **Background T0:** tiles {s, 2s, 3s, 6s} for s = 4^a 9^b 5^c 7^d — an exact tiling of all
  7-smooth numbers (split v2 = 2a + i, v3 = 2b + j). Alone it has capacity only 0.333.
- **Patch:** U = union of the T0-tiles with s ≤ S0 is re-tiled (greedy restricted to U, then an
  exact CP-SAT re-cover of the top shell maximising Σ 4/max). Every tiling found is checked to be
  an exact tiling of U with a·d = b·c. Capacity constant C = Σ_P 4/max(P) (exact rational;
  asymptotic base fraction (48/210)(A/N)·C, need > 1/2):
  S0 = 1000: 49 tiles, **C = 2.2931 → 0.524**; S0 = 10⁴: C = 2.3209 → 0.531;
  S0 = 10⁵: C = 2.3259 → 0.532 (the unprovable greedy: 0.532). All tile ratios ≤ 6.
  Stored: `data/tilings/hybrid_S1000.json` (49 tiles + rule; C as an exact fraction).
- **End to end:** `square_construct.py N N step hybrid` with this tiling solves and verifies
  n = 1000, 2000, …, 9000 (0.3–60 s).
- **Meaning.** The base side of the square architecture is now explicit and provable in
  principle: an exact-tiling check of 49 tiles (finite, decidable) + the T0 rule + a counting
  bound #rough(≤ X) ≥ (48/210)X − D. The exponent side is the explicit sorted pairing. What is
  left non-explicit is only the global ℤ⁴ balance (greedy orientations + a final CP-SAT).

## 2026-12-05 (late night) — Solver-free square construction: cores, parity blocks, first runs

- `research/scratch/explicit_construct.py`: every step an explicit rule (no CP-SAT per n).
  Fixed **cores** (`core_search.py`, `data/tilings/cores.json`): the first t column-1 tiles +
  j top exponents N−d, balanced identically in N, one per n mod 4 (j ≡ 2 mod 4 needed for odd
  residues). **Invariant:** every additive square has 0, 2 or 4 odd elements, so #odd(E) must be
  even; fixed by swapping the last gadget for one of opposite tile parity. **Parity blocks**:
  an odd-q block of length q+1 toggles the count of difference q; an even-q block of length
  q+2 ((0,2),(1,q+1),(3,4),…) toggles {2, q}; placed in the top interval, they make every
  difference count even. Balance: 4 basis directions (e1, e2, (−2,0,1,0), (0,2,0,−1)), F2 parity
  swaps, signed descending greedy per direction (complete-sequence lemma), least squares for
  the targets.
- **Results** (verified): n = 5000, 15000, 30000, 35000, 40000 solved with a parity-aware DP
  pairing (every rare difference used an even number of times); 10000, 20000, 25000 fail.
- **Failure mode:** squares built from two same-difference pairs far apart have **giant p**
  (up to ~0.7 N); a basis direction whose other coefficients sum to less than such a p cannot
  reach its target. Conclusion: a provable balance lemma needs **bounded p, q** (or giant squares
  in identical, cancelling pairs). Next: partition E directly into squares of bounded span.

## 2026-12-05 (late night) — Greedy local exponent squares: the solver-free construction works

- **Change:** E is partitioned directly into additive squares of small span by a greedy (smallest
  remaining a, the square {a<b<c<d}, a+d = b+c, with the smallest d among the next K remaining
  elements, K = 60 → 400 → 3000). No pairs, no parity blocks. Plus three balance fixes: swaps
  put coefficient-1 entries on every direction (either slot), the odd-parity swap may use any
  gadget up to N, and squares of span > 40 go to gadgets with popular directions (one span-249
  square on a direction used once broke n = 4364).
- **Results (COMPUTATIONALLY VERIFIED):** every n = 1000..6000 so far, n = 10⁴..3·10⁴ (step 5000),
  5·10⁴, 10⁵, 2·10⁵ (11 s). Below ~1000 it fails (capacity, sparse directions) — covered by
  certificates. A sweep 1000..6000 + 6001..10⁵ step 97 is running (`data/explicit/`).
- **Spans:** max 220 / 1088 / 956 / 832 / 1120 at n = 5·10³ / 2·10⁴ / 5·10⁴ / 10⁵ / 2·10⁵; the long
  ones lie in (A/6, A/3) and are forced: a square has an even number of even elements and the
  only even exponents there are sparse T0-tail classes (gap ≤ 4096, provable via 1024·j).
- **Balance lemma** written with proof (complete multisets; unimodular basis; parity) in
  `research/square_architecture.md`. The remaining gap for all n is the square partition lemma
  (E″); sub-steps and two failed alternatives recorded (forced tile {4,8,12,24}: capacity 0.464;
  class-AP partition + top absorber: too many leftovers for moderate n).

## 2026-12-05 (night, cont.) — Row scheme: a structured exponent partition (toward a proof of E″)

- `research/scratch/row_scheme.py` (PAIRING = 'rows' in `explicit_construct.py`): rows = residue
  classes mod 210. **Rough rows** are full APs of step 210 above A/6: consecutive members give
  pairs (x, x+210), and any two pairs with equal difference form a square. **Non-rough rows**:
  consecutive members ≤ 840 apart are paired; equal-difference pairs ≤ 2000 apart are grouped
  into squares; everything else (sparse/deep elements, unmatched pairs) goes to Y. **Y** is
  absorbed in increasing order: odd y by a square {y, a, b, a+b−y} of free rough numbers (the
  one with the smallest top), even elements paired consecutively, each pair (e, e+D) with a rough
  partner pair (o, o+D). **Run-parity rule:** a rough cell may be used only if every non-final
  run of its row stays even (then no rough pair crosses a hole); this needed no fallback in any
  test once unmatched pairs are dissolved before absorption. Leftovers T (≈ one per row, all
  within 1500 of M) are absorbed by the top interval via partner pairs (t, t+D); the interval
  minus the partners is cut by the greedy.
- **Results (COMPUTATIONALLY VERIFIED):** n = 5000, 7000, 10⁴, 1.5·10⁴, 2·10⁴, 2.5·10⁴, 3·10⁴,
  5·10⁴, 10⁵. Max span 1480–2561. n = 3000 fails: |I| = 169 is too small for |T| = 126.
- **Invariants found:** (i) in one rough row run, any re-pairing has an even number of
  even-multiple-of-210 pairs (a parity argument on level colours), so a single unmatched pair of
  difference 420 can never be repaired inside the rough rows; (ii) absorbing in a region whose
  rows already have holes above is impossible under the run-parity rule (rows are "locked") —
  hence the single ordered pass.
- **Why it matters:** each step is now a local rule whose success is a finite statement
  (absorber existence for every row-parity state: an F2 system per residue; non-rough row level
  patterns: periodic in the dense part; top absorption: interval with ≤ 2|T| holes). This is
  the proof template for (E″); the greedy remains the practical default (it also works at
  n < 5000).

## 2026-12-05 (night, cont.) — Class scheme + Lemma H: (E″) reduced to counting

- **F2 check of the row-scheme absorbers** (`research/scratch/absorber_check.py`): odd-absorber
  failure systems have bad affine spaces of dimension 0–1 (≤ 420 states, from mod-4 / mod-12
  coset obstructions), so no odd absorber is robust for *every* row-parity state; even-partner
  bad spaces have dimension 4–41 in 33444 of 44100 cases; pure-rough flip-4 moves through a given
  row are never robust. Conclusion: the run-parity bookkeeping is the wrong thing to prove.
- **Insight:** the run-parity rule is unnecessary. If absorber cells are *isolated* (row
  neighbours unused) a hole only creates crossing pairs of difference 420; equal-difference pairs
  group globally; ≤ 1 leftover pair per difference goes to the top set T as a *pair* (small D).
- **Class scheme** (`research/scratch/class_scheme.py`, `PAIRING = 'class'`): E below the top
  interval is ⊔_s s·(interval of 7-rough numbers). Classes paired consecutively, pairs grouped
  globally by difference, singletons absorbed (odd: 3 isolated rough cells; even: paired, rough
  partner pair), rough rows paired (differences 210/420), T absorbed in I. No search anywhere.
- **Lemma H (PROVEN, elementary; `research/scratch/holes_lemma.py`, 20000 random checks):** an
  interval minus holes pairwise ≥ 7 apart splits into squares iff the counts are consistent
  (≡ 0 mod 4, #odd even): carry gadgets c ∈ {0,2} local, c ∈ {1,3} produce difference-2 straddle
  pairs whose number is even by an #odd count. Side finding: a single even-distance hole pair in
  an interval is impossible (#odd invariant) — explains why the greedy got stuck in such tests.
- **Results (COMPUTATIONALLY VERIFIED):** n = 6000, 7000, 10⁴, 2·10⁴, 5·10⁴ and sweeps running
  (`data/explicit/sweep_class_{a,b,c}.log`). Below ≈ 6000 the top interval is too small for T.
  Balance coped with spans up to 5.6·10⁴.
- **Remaining for (E″):** quantitative only — absorber existence by counting (N(ρ) ≥ 720 valid
  residue pairs per 210², each bad cell kills ≲ 0.69 X pairs) given a local-density bound on
  singletons, and |I| ≥ ≈ 400 + 7·#holes.
- Greedy sweep (`sweep_greedy.log`) stopped at n = 56053 (all OK) to free a core for the class
  sweeps.

## 2026-12-05 (night, cont.) — Pair absorption, clean balance, proof outline

- Class scheme `ABSORB = 'pairs'`: all singletons (odd and even) are paired by parity and each pair
  gets one isolated rough partner pair (1 rough cell per singleton instead of 3); ≤ 3 elements
  from the bottom of I fix both parities. No fallbacks for n = 6000..2·10⁵ (tests).
- `explicit_construct.py`: A computed from one sorted enumeration (identical output, 5–10× faster
  overall; n = 10⁵ in ≈ 1 s including the exact check).
- `research/scratch/clean_balance.py` (`ASSIGN = 'clean'`): squares sorted by size are dealt to
  gadget types in proportion to the type sizes; a coefficient 1 goes to the direction with fewer
  1s; parity fixed by swapping (1,2)-blocks; non-basis directions keep their greedy residual,
  the unimodular basis absorbs it exactly (Lemma Z*: only the 4 basis directions must be
  complete). 197/197 sampled n in 6000..18000 and n = 5·10⁴, 10⁵, 2·10⁵ verified. Data at
  n = 5·10⁴: 48 gadget types, 36 directions; only 9% of squares have both coefficients ≤ 2.
- Full sweep of every n in 6000..10⁵ (class scheme, heuristic balance) running in 3 shards,
  logs `data/explicit/class_all_*.log`, auto-committed.
- New `research/proof_outline.md`: ranges (≤ 1000 Lean; 1000–6000 greedy sweep; 6000–10⁵ class
  sweep) and the explicit lemmas (B), (E), (Z) still needed for n > 10⁵, with crude thresholds
  (absorber counting: N ≥ 10⁶ crude, ≈ 1.5·10⁵ with exact singleton counts).

## 2026-12-05 (late night) — Lemmas (B), (E1), (Z1/Z2) made concrete

- **(B)** `research/scratch/capacity_check.py`: G(A) = Σ_τ Φ(A/max τ) − t by a sieve of gadget max
  cells gives the exact A(n) for every n ≤ 2·10⁶ in 0.5 s (matches the construction). Min |I|/N:
  0.0427 on [6000, 10⁵], 0.0456 on [10⁵, 5·10⁵], 0.0460 beyond; analytic margin
  (8/35)·0.965·C/4 = 0.12645 > 1/8.
- **(E1)** proof variant of the class scheme (`class_scheme.PROOF`): top singletons, top leftover
  pairs, isolated partners anywhere in [A/6, M − D). Counting lemma: ≥ 15⌊(M − α − D)/210⌋
  candidates, ≤ 12 i killed before pair i. `singleton_count.py` computes the singleton positions
  exactly from the class structure (period tables; 2 ms per n; |S| and D_max agree with the
  construction) and `e1_scan.py` checks the inequality for every n: holds for all n ≥ 25 742
  (scan to 10⁶ running, `data/explicit/e1_scan.log`). Analytic for A ≥ 1.9·10⁶ via
  |S| ≤ 3Ψ(A,7), Ψ(x,7) ≤ (ln x + ln 210)⁴/(24 ln2 ln3 ln5 ln7), and the T0-min singletons
  {s} (s ∈ (A/6, A]) meeting every [x, 1.103x] in both parities (finite check + scaling by 9 / 5),
  giving D ≤ 0.21A.
- **(Z)** `clean_balance.py` rules made provable: Z2 — two blocks first to ≤ 4 types whose
  dv + du span F2⁴; A0 — 210 blocks each to (d7,e1), (d5,e1), (e1,e2); A2 — a basis direction
  takes the larger coefficient; squares with a coefficient > 5000 go to (e1, e2). Completeness
  ratios ≥ 9.8 (n = 6000), ≥ 18 (n ≥ 2·10⁴); 248/248 sampled n in [6000, 30000] verified.
- Remaining for n > 10⁵ (see `research/proof_outline.md`): write-ups of the counting arguments
  (routine), the analytic (Z1) counts, and accounting for the parity-swap gadget / core
  perturbations in the exact per-n checks.

## 2026-12-05 (night) — every lemma checkable; interval verification to A = 10¹²; E1 correction

- **Correction (E1, analytic part).** A T0-min s is a size-1 class only for s ∈ (A/5, A]: for
  s ∈ (A/6, A/5] the class is {s, 5s} and has no singleton. The earlier "D ≤ 0.21A" used
  (A/6, A] and is wrong there. The corrected bound (`singleton_count.t0_gap_bound`) takes
  the largest same-parity gap among {A/6} ∪ {T0-mins in (A/5, A]} ∪ {A + 3}, allowing any one
  T0-min to be deleted by the parity swap, and gives D ≤ 2g ≈ 0.26–0.36A. It still leaves a margin
  linear in A. Independent checker of step 7: please use this version.
- **Proof variant made robust to the parity swap**: the top interval starts at A + 1, and the
  swap gadget's cells above A become Lemma H holes. With |T| < 8, T cells are absorbed one by
  one by squares {y, a, b, a + b − y} (three holes each), so no T pair of difference < 7 arises.
- **(E1) exact per-n scan with perturbation slack** (`e1_scan_robust.py`, |S| + 121): holds for
  every n ≥ 64482 so far (scan to 1.2·10⁶ running).
- **(Z) redesigned so that it is provable** (`clean_balance.assign_proof`, ASSIGN = 'proof'):
  * squares with max > X = N/50 go only to T0 and (d5, e1); everything else is dealt by D'Hondt;
  * fixed orientation rules (e2 takes 2/3 of T0's larger coefficients, d7 always in (d7, e1)).
  Lemmas:
  * (a) a basis direction is complete once its coefficients ≤ 210 sum to ≥ N (≥ X for d7);
  * (b) residual lemma for the signed greedy, |r| ≤ max(1, max_i (c_i − Σ_{l>i} c_l)), so every
    non-basis residual is ≤ max(210, X − s210(δ));
  * (c) the basis targets are then ≤ Σ|coords|·ρ + 8.
  The big-square count is bounded through the periodic pairing pattern (next-distance table per
  gap and phase). Fast checker `z_check.py` (6 ms per n): holds for every n ≥ 59438 so far.
  Verified end to end at n = 3·10⁴ … 3·10⁵. Measured s210/N: e1 3.0, e2 2.5, d5 1.45 (lower
  bounds 1.03–1.6).
- **Interval verification** `grid_check.py`: on A-intervals of ratio 1.003, every quantity is
  bounded for all A in the interval, and n is bounded via the exact G(A). It runs from
  A = 1.5·10⁶ and has passed 8·10¹⁰ with no failure (target 10¹²). Beyond that all error terms
  are polylogarithmic; the analytic write-up is OPEN.
- Map updated: `research/proof_outline.md`. Cube sweep paused at n = 1791 (restartable) to free
  CPU for the scans.

## 2026-12-05 (late night) — independent audits (E1, capacity, literature) incorporated

Three independent audit reports (another agent) are on `origin/audit/e1:REPORT.md`,
`origin/audit/capacity:REPORT.md`, `origin/audit/literature:ADJACENT_LITERATURE.md`.
* **E1 survives.** The per-period count 15 is exact and attained (D = 2), the 12i over-count is
  valid, and a brute-force check found no violation. The statement lacked the hypothesis
  "D even" (false for odd D). It holds in the construction, because pairs are same-parity, and is
  now in `research/proof_draft.md`.
* **Capacity (B) survives, with constant fixes.** C = 19660913399/8573040000 ≈ 2.2933420816 (the
  docs had 2.2931). sup|Φ(x) − 8x/35| = 53/35 ≈ 1.5142857, so the stated bound 1.514 was false.
  `capacity_check.E_PHI` is now computed exactly (asserted = 53/35, rounded up to 1.5143).
  The analytic route alone covers n ≥ 83769; below that the exact sieve covers every n.
  A ≤ 0.965N fails at 59 n in [1992, 3164]. Nothing in the class-scheme lemmas uses it: those
  apply from ~7.7·10⁴, and smaller n are covered by direct computation. tail_check uses 1.6 ≥ 53/35.
* **Literature.** No prior theorem settles the problem; it is open. Noted necessary conditions:
  ∏ side = perfect square, forced exponents for primes p > 2n/3. Both are consistent with our
  construction (the gadget identity forces equality).

## 2026-12-05 (late night, 2) — checker audit: 1 bug, 2 gaps, 7 smaller items, all fixed

The independent checker audit is in `research/scratch/AUDIT_checkers.md`.
1. **BUG, fixed:** `clean_balance.assign_proof` gave the larger coefficient of one-basis types
   to the NON-basis direction, the opposite of the checkers and docs. So the code that ran was
   not the one certified. Under the inverted rule (Z1) fails for d5 at every n, so the code was
   changed, not the checker. With the fix, the end-to-end exact check passes at n = 70001,
   80000, 100000. Class-sweep solutions are still valid: each is exactly verified on its own.
   But proof-variant runs before this commit used the inverted rule.
2. **GAP, fixed:** removing h isolated cells from a rough row can lose up to h + ⌈h/2⌉
   210-pairs, not h. All checkers now charge 1.5(|S| + 18) + 24. The (Z) threshold rises from
   ~59k to ~66–70k, still below the E1 threshold 77170.
3. **GAP, fixed:** a forced last pair at distance 210 has no isolated partner. New
   `class_scheme.pair_singletons` re-pairs the last 4 of that parity, and pairs now lie within 4
   consecutive same-parity singletons. `t0_gap_bound` requires ≥ 4 T0-mins per parity, and
   D ≤ 2g still holds (4-step ≤ 2 × two-step).
4.–10. Fixed in the checkers: the last-pair off-by-one in grid (and b ≤ A + 8); top endpoint
   A + 12 in Lemma D; the (A/6, A/5] text; `back` with room + 6; |I| − 12 for blocks; a
   parity-rank-4 check; and cap/2 ≥ PRE + 2, plus a 1-per-direction argument in Lemma C. The
   holes count in Lemma H's text is corrected to ≤ 58 < 70.
E1, Z and grid scans were restarted on the fixed checkers. Tail rerun: OK, unchanged margins.
* Thresholds on the fixed checkers: (Z) last failure 70029, (E1) last failure 77169 (scans at
  114k / 200k so far, no failures above). The grid rerun has 4477 intervals and 0 fails. The class
  sweep (at ~38k) must reach 77169.

## 2026-12-05 (late night, 3) — audit of the period tables and of Lemma P (Pd)

`research/scratch/AUDIT_tables.md` (independent agent). No bug. The 210-periodic tables (RES,
GAP, CNT, LAST, NXT, `_count_big`), `classes`, `singletons` and the tile cover all match a
brute-force re-derivation. `nbig_bound` is a valid bound. The (Pd) *argument* had a gap: it
missed deletion crossing pairs (gaps outside {2,…,10}), the bottom insertion at ρ_{i0−1}, new top
pairs, and last pairs after a phase switch. The per-type tally 3·8 + 3·3 + 7·2 = 47 ≤ 80 now
replaces it in `proof_draft.md`. (P1) and (P2) are corrected: k₀ = ρ_{i0−1}, and ≤ 3 deleted cells
≤ A. `top_pair_index` now returns None for empty patterns; the spurious index it returned before
could only over-count. The (Z) margin just above 70030 is razor-thin, so the combined threshold
is stated as 77170 = E1, where (Z) has ≥ 3.5% slack.

## 2026-12-05 (late night, 4) — Lemmas C and R formalised in Lean

`PowerProducts/Complete.lean`, standard axioms only, passes `scripts/check.sh`:
* `Complete.exists_sublist_sum`, `Complete.exists_signed_sum`: in a complete list, every target
  of the right parity with |t| ≤ sum is a signed sum;
* `complete_of_blocks`: Lemma C's criterion (a 1, ≥ P coefficients in {1, 2}, and coefficients
  ≤ P summing to ≥ max − 1), for a decreasing list;
* `signedGreedy_abs_le`: Lemma R. It needs no sorting, only the suffix condition.
The balance step's pure combinatorics is now Lean-verified. Still on paper: Lemma H, Lemma Z*
(unimodular basis targets) and the counting lemmas.

## 2026-12-05 (late night, 5) — Lemma H formalised in Lean

`PowerProducts/Holes.lean`, standard axioms only, `scripts/check.sh` passes. `holes_lemma`: if
the holes in [lo, hi] are ≥ 7 apart and lie in [lo + 3, hi − 3], and [lo, hi] \ holes has size
≡ 0 (mod 4) and an even number of odd elements, then [lo, hi] \ holes is, as a multiset,
exactly the entries of a list of additive squares (a + d = b + c). The proof is a left-to-right
induction carrying at most one pending pair (h − 1, h + 1). Two pending pairs form a square, and
a pair still pending at the end contradicts the parity count. The square partition's pure
combinatorics (Lemmas C, R, H) is now all Lean-verified. Still on paper: Lemma Z* (unimodular
basis targets) and the counting lemmas, which are checked by scripts.
* Lemma Z* added to `Complete.lean` (`basis_absorbs`, `basis_decomp`). The balance step's algebra is now Lean-verified; only its counting inequalities rest on scripts.

## 2026-12-05 (early morning) — E1 scan complete

- `e1_scan_robust` (fixed checkers) finished [60000, 1 200 000]: `DONE ... fails 11714`, every
  failure ≤ 77169 (last `FAIL 77169 -9`); (E1) holds for every n in [77170, 1.2·10⁶]. The grid
  check (4477 intervals) and tail check cover beyond. Log: `data/explicit/e1_scan_robust.log`.
- Z scan at n ≈ 1.005·10⁶, last failure 70029. Class sweep (6000..) near 73000.

## 2026-12-05 (morning) — computer-assisted proof complete; owner requires full Lean proof

- Class sweep (`class_sweep.py`, 3 shards) covers every n in [6000, 77169]: 71170 OK lines, no
  failure, no gap. Shards stopped past 77600 (overlap only). With the greedy sweep (1000..6000),
  Lean ≤ 1000 and the lemmas from 77170, **every n ≥ 3 is covered by a computer-assisted proof**.
- End-to-end review of `proof_draft.md` as a proof (sub-agent; `research/scratch/AUDIT_proof.md`):
  no BUG. The ranges join: A(n) is monotone, A = 1.5·10⁶ is first reached at n = 786302, so the
  per-n scans are needed only to 786302. There are 4 GAPs (the conclusion still holds) and 12 NITs.
  The E1 margin at 77170–77173 is only 3.
- **Owner: full Lean certification is mandatory.** New plan `research/plan_full_lean.md`.
- Kernel throughput measured (`research/scratch/bench/kernel_throughput.lean`): 10⁵ `Nat`-recursion
  steps take ≈ 4 s, 10⁵ list-fold steps ≈ 8 s, 2.1·10⁴ gcds ≈ 3 s. Hence the per-n scans cannot be
  replayed in Lean, and stored certificates are feasible only up to N₀ ≈ 3000–5000. The critical
  path is threshold reduction (R1) or cheaper certificates.

## 2026-12-05 — WP2 started: Φ bound and T0 ratios in Lean

- `PowerProducts/Rough.lean`: `roughCount` (Φ), `roughCount_add_210`, `roughCount_mul_add`,
  `roughCount_bound` (−53 ≤ 35Φ(x) − 8x ≤ 53 and 8(x+1) − 35Φ(x) ≤ 53, i.e. the exact 53/35 of
  the capacity audit; the residues are checked by the kernel), `roughCount_eq_card`.
- `PowerProducts/T0Ratio.lean`: Lean version of `t0_ratio_check.py`. A generic lift
  (`cover_lift`, `Next.lift`, `Next2.lift`; closure under ×9 / ×4) and a kernel-checked chain
  certificate on [10⁵, m·10⁵) (`chain1_cover`, `chain2_cover`). Main: `oddT0_next`, `oddT0_two`,
  `evenT0_next`, `evenT0_two`. Integer t; real t follows via ⌊t⌋.
- check.sh passes; standard axioms only.

## 2026-12-05 — WP1: designs ⇒ solutions; first square-design certificate

- `PowerProducts/Design.lean`: `Item` (lhs, rhs, smooth defects dl, dr as ℕ⁴ exponent vectors),
  `items_defect`, `balanced_of_items`, `solution_of_items`. `SqGadget` (tile vectors t1 + t4 =
  t2 + t3, multiplier k, exponent square, flip) with `SqGadget.valid`. Decidable certificate
  form `solution_of_sqCert` (core balanced by `decide`, gadget checks, total defect,
  `fastPermCheck`).
- `scripts/square_lean.py N`: re-reads the square construction's output as `SqGadget`s. At
  n = 3000 (greedy variant): 749 gadgets, kernel check 6.5 s, 67 KB
  (`research/scratch/sq/N03000.lean`, compiled with `lake env lean`).
- Proof variant end to end: fails at n = 1000 (base short) and 1500–4000 (top absorption),
  succeeds at 6000, 8000, 12000 and 20000 (≈ 0.1–0.2 s each). Target N₀ ≈ 6000 (plan §2).
- Fix: master commit with `Design.lean` failed the axiom audit of `scripts/check.sh` (its awk
  dropped nested namespaces `V4`, `SqGadget`, giving unknown constants). I missed it because I
  piped check.sh into `tail`, which hides the exit code. Fixed the audit to keep a namespace
  stack; check.sh now passes with every Design theorem audited (standard axioms only). Always
  test `check.sh` by its exit code.
- `PowerProducts/Tiling.lean`: `smooth_rough_unique`, `exists_smooth_rough`, `coprime_210_iff`;
  `Tile`, `t0Tile`, `fixedTiles` (49, from `hybrid_S1000.json`), `tileOf`; `mem_tileOf`,
  `tileOf_of_mem` (partition), `tileOf_good` (relation, increasing, max ≤ 6 min). The fixed part
  is a kernel check over a 10×8×5×4 box (`fixedOK_true`, a few seconds).
- `PowerProducts/Gadget.lean`: `sv`, `rough`, `cellMax`, `cellMin`, `gadgetCells`;
  `le_cellMax`, `cellMax_le_six`, `gadget_of_cell`, `cellMax_of_cell`, `nonbase_gt` (B2),
  `card_fiber_sv`, `gadgetCount`, `gadgetCount_ge` (capacity lower bound by any finite set of
  tile tops; (B3) needs only this lower bound, so a finite tile list suffices and no tail
  estimate of Σ 1/max τ is needed for it).
- `gadgetCount_linear`: G(A) ≥ (8A/35)·Σ_{v∈L} 1/val v − (61/35)|L| for a duplicate-free list of
  tile tops L (checked by `IsTop`, kernel-decidable). With L = tops ≤ 10⁵ (132 tiles,
  Σ = 0.572832; C/4 = 0.573336) the (B3) requirement A ≤ 0.9573 N holds from N ≈ 6.7·10⁵. Below
  that, (B3) will be checked on n-intervals with exact Φ sums (monotone in A). This needs a
  closed-form `roughCount` (48⌊x/210⌋ + table) for kernel speed.
- `PowerProducts/Core.lean`: the cores of `cores.json` as exponent-vector entries; `core_balanced`
  (all four, every N ≥ 20; closes GAP 3 "Lemma 0" of `AUDIT_proof.md`). `Rough.lean`:
  `roughCountFast` (48⌊x/210⌋ + table) with `roughCountFast_eq`.
- `PowerProducts/Base.lean`: `coreCell`, `topCell`, `gcount`, `baseSet`, `card_baseSet`
  (4 cells per gadget), `gcount_succ_le`, `gcount_mono`, `gcount_ge_six`, `gcount_unbounded`,
  `selA`, `gcount_selA` (exactly G gadgets at the threshold).
- `PowerProducts/RoughSeq.lean`: RES, `rho`, `rho_coprime`, `roughCount_rho`, `rho_of_coprime`, `rho_add_48`, `rho_gap` (GAPS = {2,4,6,8,10}), `rho_lt_succ`.
- `PowerProducts/Classes.lean`: `roughCount_mono`, `rough_le_iff`, `nonbase_iff_index` ((B1): each class s·K_s is an interval of rough indices).
- `PowerProducts/Squares.lean`: `pairsToSquares` with `pairsToSquares_isSq` (common difference ⇒ squares) and `pairsToSquares_flat` (cover exactly the pairs).

## 2026-12-05 — Owner: milestone M1 = Lean proof for all sufficiently large n

- Finite range deferred; R1 agent asked to wrap up. With N₀ free, every counting condition is
  constant-factor linear vs polylog. Plan §5 records design M1: classes cut into 96-index
  chunks (few square shapes), the same E1/rows/top-interval steps, and a new balance argument:
  exact cancellation of same-type gadget pairs with identical-shape squares, plus an absorber of
  all-basis gadgets signed by Lemmas C and Z*. This removes D'Hondt, Lemma N and the Lemma W
  bookkeeping from what must be formalized. Each step is to be validated in Python before it is
  formalized.

## 2026-12-05 — Construction M1 (large n): prototype works end to end

- R1 (sub-agent) final report: `research/scratch/r1/REPORT.md` (E1 to about 25100 with exact
  accounting; (Z) is the obstacle below about 34000; route E1-a/c + Z-W proposed). Deferred
  (finite range).
- New construction **M1** for large n, designed for formalization
  (`research/scratch/m1/construct_m1.py`). The simplifications are:
  - classes in 96-index chunks;
  - each singleton gets a nearby rough cell and a partner pair in the top interval, so there is
    no Lemma D, no E1 counting and no parity pairing;
  - rows are paired consecutively with any differences;
  - the balance step is exact cancellation (same-type gadget pairs with equal-shape squares)
    plus an absorber of all-basis gadgets that takes every irregular square, signed by Lemma C,
    with parity fixed by ≤ 4 flips (one gadget of an odd-parity-weight type).
- Densities (`gadget_types.py`): AB gadgets 0.0391A (e1,e2) + 0.0229A (d5,e1) + 0.0127A
  (d7,e1) ≈ 0.075A, against about 0.048A row squares, which the absorber takes. N ≈ 1.048A.
- Verified solutions (independent `verify.check`) for n = 400000..400006, including parity-swap
  cases. Failures at 2·10⁵ come only from the room in the top interval (|S| ≈ 960 singletons ×
  2 holes × spacing 7 against |I| ≈ 18400). Asymptotically |S| = O(Ψ(A)) is polylogarithmic.

## 2026-12-05 — `research/asymptotic_proof.md`: complete proof draft for all large n (M1)

- Written proof of construction M1 with explicit conditions (§5) and a threshold
  (`research/scratch/m1/threshold.py`): A₀ ≈ 3.1·10¹¹ with the crude exponent-box bound for Ψ
  (n ≳ 1.7·10¹¹). With refinement (R), class leftovers paired and grouped as in Lemma S, it is
  4.9·10⁹. Above that the conditions hold as O(log⁴ A) demands against linear main terms.
- The infinite case needs no computation. All remaining uncertainty is in formalization. §7 maps
  each piece to the Lean modules: PROVEN pieces and to-do pieces (parity swap, runs/chunks,
  Ψ box bound, near rough cell, rows, top interval, abstract Lemma Z, threshold, assembly).
- Prototype sweep: every n tested OK by the independent checker: 300000..531033 step 7001 and
  400001..400034 consecutively (68 values, sweeps then stopped to free CPU for Lean). No failures.

## 2026-12-05 — M1 Lean foundations (four modules, check.sh passes)

- `PowerProducts/QGadget.lean` (me): gadget with an exponent quadruple a+d=b+c, which covers all 8
  orientations; `QG.valid`; `QG.defZ_eq` (defect ±((b−d)u + (c−d)v) in ℤ⁴);
  `solution_of_QGs`: a balanced core plus valid QGs with total defect 0 whose numbers are a
  permutation of 1..2n give `Solution n`. This is the final assembly interface for M1.
- Sub-agents, each in a separate file:
  - `Signs.lean`: `Complete.exists_signs`, and `exists_signs_of_blocks` (Lemma C with
    per-position signs, no sorting);
  - `Pairing.lean`: `pairUp`, `exists_key_pairs` (≤ 1 leftover per key), `exists_diff_squares`
    (needs p.1 ≤ p.2; counterexample recorded in the file);
  - `Psi.lean`: `card_smooth_le` (#smooth ≤ A is ≤ (log₂A+1)⁴) and `polylog_le_linear`.
- Independent audit of `asymptotic_proof.md` still running.

## 2026-12-05 — M1 Lean: Orient, Absorb, Chunks; audit of the proof received

- `PowerProducts/Orient.lean`: `orientQ` (8 symmetries of a square), `mkQG`, `mkQG_ok`,
  `mkQG_nums`, `mkQG_defZ` (defect = ±p'·u ± p·v or ±p·u ± p'·v with free signs and swap).
- `PowerProducts/Absorb.lean`: `buildW_spec`, `absorb`: absorber entries of the types (e1,e2),
  (d5,e1), (d7,e1) and sign lists hitting `basisCoord (−R)` on the four coefficient lists give
  valid gadgets with total defect −R using exactly the entries' numbers (Lemma Z, step "absorb").
- `PowerProducts/Chunks.lean` (sub-agent): `chunkQuads` / `runQuads` are squares partitioning
  class runs of 96 indices; `chunkQuads_shape`; `chunkQuads_shift_shape` (chunk c+96 has the
  same shapes as chunk c, which gives exact cancellation in Lemma Z).
- Independent audit of `asymptotic_proof.md` (`research/scratch/m1/AUDIT.md`): 4 BUG, 4 GAP,
  6 NIT; all fixable, construction sound. Most important: (I2) constant 66h₀ needs b's range
  narrowed to [a+7, a+7+26h₀] (else 79h₀ and A₀ ≈ 3.27·10¹¹); Lemma H gives ≤ ⌊3h/2⌋
  non-block squares, not h; no upper bound on N stated (N ≤ 2A + 26 suffices); threshold.py
  checked grid points only (auditor re-checked per interval with the fixes: passes from 3.1·10¹¹).

## 2026-12-05 — Audit fixes applied to `asymptotic_proof.md`; threshold re-checked on intervals

- All audit findings addressed in the text: (I2) now 52h₀ with b ∈ [a+7, a+7+26h₀]; Lemma H gives
  ≤ ⌊3h₀/2⌋ non-blocks (irregular total still ≤ 2h₀); (S1) with D̄ − 106; Φ(A/10) − 2,
  Φ(A/18) − 2; explicit N ≤ 2A + 26; (R) squares (≤ 24(Ψ+3)) counted in 𝒬_W; |X| ≤ 47;
  Lemma Z hypotheses |𝒬_W| ≥ 660 + 4K + 2 and (Z4) ≥ |X| + 1.
- `threshold.py` rewritten: every interval [L, 1.01L] checked (supplies at L, demands at 1.01L),
  K from N ≤ 2A + 26. All 4000 intervals pass from A₀ ≈ 2.45·10¹¹ (simple) and 3.6·10⁹ (with
  (R)); the 52h₀ fix lowers A₀ from the earlier 3.1·10¹¹.
- New Lean to-do from the audit: strengthen `holes_lemma` (blocks ++ M, |M| ≤ ⌊3h/2⌋).

## 2026-12-05 — M1 Lean: NearRough, Cancel

- `PowerProducts/NearRough.lean` (sub-agent): `exists_rough_in` (a fresh rough number in (a, b]
  when 35·|F| + 106 < 8(b − a)), `near_rough` (§3.2: distinct rough cells o(e) ∈ (A/6, A] with
  7 ≤ |o(e) − e| ≤ D for all singletons, given D ≤ 5A/12 and 35(|S| + |forb|) + 1048 < 8D).
- `PowerProducts/Cancel.lean`: `ish` (integer shape), `Tile.typ`, `cancel_pairs` (§4 step 2: gadget
  pairs of equal type with square pairs of equal shape, orientations (+,+)/(−,−), total defect 0),
  `plus_gadgets` (X gadgets with signs +,+ and chosen swap).

## 2026-12-05 — M1 Lean: TopInterval (audit GAP 3 closed), AbsorbRich

- `PowerProducts/TopInterval.lean` (sub-agent): `holes_lemma_nb` (Lemma H plus
  2·#non-block ≤ 3·#holes, the audit's ⌊3h/2⌋) and `top_interval` (§3.4 in full: greedy triples
  {z, a, b, c} and partner pairs (t, t + D) as holes ≥ 7 apart, Lemma H below h*, blocks above;
  ≥ (hi − lo)/8 blocks; 2·#non-blocks ≤ 8·#pairs + 11·#singles). Room hypothesis is linear in the
  numbers of pairs/singles plus Dmax and Y, so it holds for large A with any constants.
- `PowerProducts/AbsorbRich.lean`: `signs_of_rich` (a coefficient list with ≥ 210 values in {1,2}
  including 1, and h values 210 with N ≤ 210|h|, can be signed to any t with |t| ≤ 210|h| and the
  right parity), `parity_fix` (the four flips reach all 16 parity patterns; τ* = {21,24,28,32}).
- Decision: the Lean target is `∃ N₀, ∀ n ≥ N₀`, so every threshold condition is proved
  asymptotically (linear main term against polylog demands); constants need not be optimal.

## 2026-12-05 — M1 Lean: Rows

- `PowerProducts/Rows.lean` (sub-agent): `row_pairs` (consecutive remaining cells of a row differ
  by 210m, m ≤ 1 + #removed between; #pairs with m ≥ 2 ≤ #removed row cells), `rows_squares` and
  `rows_squares_disjoint` (all rows: squares Q with q.2.1 = q.1 + 210m, ≤ |O| + 1 leftover pairs
  of difference ≤ 210(|O|+1), T cells at the row tops, Σ len ≤ 4·#210-squares + #rows + 3|O| + 2).

## 2026-12-05 — M1 Lean: ClassDecomp

- `PowerProducts/ClassDecomp.lean` (sub-agent): `smoothList`, `classRun`, `nonbase_perm`
  ({x ∈ [1, A] : A < cellMax x} is exactly the disjoint union of the class runs),
  `smoothList_length` (≤ (log₂A + 1)⁴ classes), `mem_classRun`, `sv_rough_smooth_mul`.

## 2026-12-05 — M1 Lean: RunChunks

- `PowerProducts/RunChunks.lean` (sub-agent): `run_chunks` — a class run with an arbitrary set D
  of deleted numbers splits into chunk squares (q.2.1 = q.1 + s·g, g ∈ {2,4,6,8,10},
  q.2.2.1 = q.1 + 210s) and ≤ 95(|D| + 1) leftovers; `run_chunks_aux` (bound per deleted index).

## 2026-12-05 — M1 Lean: AbsorbAll (absorber + singles + parity, complete)

- `PowerProducts/AbsorbAll.lean`: `absorb_all`. Inputs: singles X (blocks, signs +) and one
  single xs of type typStar = ((3,0,0,−1),(2,−1,0,0)); absorber families of types (e1,e2),
  (d5,e1), (d7,e1) given as lists of (gadget, square): flip blocks b1..b3, block lists A1, B1,
  A2, A3 (≥ 210 each), 210-square lists H1, H1', H2, H3 (≥ K each), arbitrary normalized rest
  O1..O3; N ≤ 210K, 12M(|X|+1) ≤ 210K (M bounds the tile directions). Output: valid QGs with
  total defect 0 using exactly these numbers. Parity is chosen by `parity_fix`; signs by
  `signs_of_rich` (Lemma C). What remains of Lemma Z is the selection (pairing by type/shape,
  choosing X, W and the absorber lists from the raw gadget and square lists).

## 2026-12-05 — M1 Lean: GadCounts; Lean assembly plan

- `PowerProducts/GadCounts.lean`: `tile_count_ge` (non-core gadgets of the tile of a top v with
  max ≤ A number ≥ Φ(A/val v) − 1); the four tiles used by Lemma Z: {1,2,3,6} (typAB1),
  {4,5,8,10} (typAB2), {7,9,14,18} (typAB3), {21,24,28,32} (typStar), verified by `decide`;
  `t0Tile_typ` (all T0 tiles have type (e1, e2)); `tyAll` (≤ #fixedTiles + 1 types) and the
  coordinate bound 10 (`fixed_typ_bound`, `typ_mem_of`).
- `research/m1_lean_plan.md`: assembly plan of `power_products_large`, proven pieces, pieces in
  progress (LemmaZ selection, Layout with parity swap, RoughRows), and what remains.

## 2026-12-05 — M1 Lean: RoughRows

- `PowerProducts/RoughRows.lean` (sub-agent): `rough_run_rows` (the rough class run ρ_i,
  i ∈ [lo, hi), is a union of ≤ 48 rows c + 210t with distinct residues mod 210, each reaching
  within 210 of the top), `classRun_one_perm`, `rho_add_mul_48`, `rho_mod_210_inj`.

## 2026-12-05 — M1 Lean: Layout (Lemma B with the parity swap) PROVEN

- `PowerProducts/Layout.lean` (sub-agent, 818 lines): `layout` — for n ≥ 10⁶ there are r = n % 4,
  A, a gadget list (fixed or T0 tiles, rough multipliers) with |gads| = gcount r A, and lists
  Del, Add (parity swap: the gadget of A is replaced by {4,5,8,10}·k′ or {1,2,3,6}·k′, k′ the least
  rough with top > A) such that the balanced core, the gadget cells and
  E = classRuns(A) \ Del ++ Add ++ (A, 2n − j_r] \ Del form a permutation of [1, 2n]; #odd(E) even;
  core pairs + 4·|gads| = n; per-tile gadget counts within ±1 of the Finset counts; size bounds
  4|gads| ≤ A, N ≤ 2A + 26, 103A ≤ 100(N − j_r), n ≤ A + 16. The linear lower bound uses the 49
  fixed-tile tops (Σ 1/val ≥ 91/160, slope 64/35·Σ > 1.04).
- Note: Add elements satisfy A ≤ 6x (not A/6 < x; equality occurs for {1,2,3,6}·k with A = 6k).

## 2026-12-05 — M1 Lean: Lemma Z selection PROVEN

- `PowerProducts/LemmaZ.lean` (sub-agent, 578 lines): `lemmaZ` — gadgets (GOk, types in a Finset
  Ty, coordinates ≤ M) and normalized squares Qreg ++ Qirr (entries ≤ N, Qreg shapes in Sh) with
  |gads| = |Q|, ≥ |Ty| + 900 blocks in Qreg, ≥ 4K 210-squares in Qirr, N ≤ 210K,
  12M(|Ty|+2) ≤ 210K, ≥ 2 star gadgets, AB counts ≥ 2K+440, K+230, K+230 and
  |Qirr| + |Sh| + |Ty| + 1000 ≤ c_AB ⇒ valid QGs, Σ defZ = 0, numbers exactly gadgets ++ squares.
  Pairs by key, star pair, blocks, absorber (`lz_absorb` on `absorb_all`), `cancel_pairs`.
- Lean note: splits written as `l.length = a + l2.length` instead of `l.length - a`; the latter made
  `omega` exhaust memory.

## 2026-12-05 — M1 Lean: exponent partition (Lemma E) PROVEN

- `PowerProducts/ExpPartition.lean` (sub-agent, ~700 lines): `exp_partition` — for 100 ≤ A,
  10⁷P ≤ N − j − A, N − j ≤ 2A + 26, |Del|, |Add| ≤ 4, Add ⊂ [A/6, A], Del ≤ A + 100,
  |E| ≡ 0 (4), #odd(E) even: E ~ squares Qreg ++ Qirr, all NormSq, Qreg shapes in
  `shapeSet A` (≤ 5P + 1), #blocks ≥ (N−j−A)/8 − 200, 4|Qirr| ≤ |R| + 20000P,
  |R| ≤ 4·#210-squares(Qirr) + 2000P, where |R| = Φ(A) − Φ(A/6). Chunks (`run_chunks`), near
  rough cells, rows of R (`rows_squares'`, a local variant recording LP differences 210m),
  top interval; top non-blocks normalised by `normQ`.
- The `DecidablePred IsBlk` instance now lives in `AbsorbAll` (`decIsBlk`), shared by LemmaZ and
  ExpPartition.

## 2026-12-05 — MILESTONE M1: `power_products_large` PROVEN in Lean

- `PowerProducts/Large.lean`: `power_products_large : ∃ N₀, ∀ n ≥ N₀, Nonempty (Solution n)`,
  axioms propext / Classical.choice / Quot.sound only, `scripts/check.sh` rc 0.
- Assembly: `layout n` (n ≥ 10⁶) → `exp_partition` → gadget type counts (`gads_tile_count`: tiles of
  tops 6, 10, 18, 32 give ≥ Φ(A/m) − 2 gadgets of types AB1, AB2, AB3, star) → `lemmaZ` with
  N = 2n, K = 2n/210 + 1, M = 10, Ty = tyAll (≤ 50), Sh = shapeSet A → `solution_of_QGs`.
  All nine lemmaZ size conditions and the exp_partition size conditions close by `omega` from
  10⁹(log₂A+1)⁴ ≤ A and `roughCount_bound` at A, A/6, A/10, A/18, A/32, as predicted.
- Lean note: `omega` hit maxRecDepth on goals containing `tyAll.card`; abstracting it with
  `obtain ⟨T, hT⟩ : ∃ T, tyAll.card = T` fixed it.
- N₀ here is 2^(10⁹) + 10⁶ (from `polylog_le_linear`); next: an explicit, small N₀.
- Explicit threshold: `polylog_explicit` (10⁹(log₂A+1)⁴ ≤ A for A ≥ 2⁵⁶, induction with
  (m+1)⁴ ≤ 2m⁴) gives `power_products_ge : ∀ n ≥ 2⁵⁶ + 10⁶, Nonempty (Solution n)`.
  The assembly is now `power_products_of_polylog A₀ hA₀`, so a smaller A₀ only needs a sharper
  polylog bound (the binding condition is exp_partition's 10⁷P ≤ N − j − A with N − j − A ≥ 0.03A).

## 2026-12-05 — Threshold reduction started: cost model, M2 prototype

- Owner: "Go ahead with lowering the threshold." Plan and cost model: `research/threshold_plan.md`
  (per-n certificates feasible only to N₁ ≈ 1–2·10⁴; above that a worst-case, A-interval-checkable
  general theorem; gates G1–G3).
- M1 prototype fails below ≈ 2·10⁵ (singletons need 2 holes each in the top interval).
- **M2 prototype** (`research/scratch/m2/construct_m2.py`): singletons matched by difference
  (two near-rough pairs with equal d form a square; only ≈ 10–50 open pairs need the top
  interval), odd row tops paired at half shift and grouped by difference.
  Independent check OK for every sampled n = 32000..120000 (step 4000). Failures: 24000, 28000
  (Lemma C blocks in Z), 20000 (a row leftover pair with d ≈ |I|). Next: dyadic completeness (C*)
  instead of 210 blocks per absorber family.
- M2 prototype, continued: (i) dyadic chains in the absorber — 4 blocks per AB type plus, per basis
  direction, a chain of medium squares whose small coefficient is ≤ (sum so far) + 1 until the sum
  reaches 210 (Lemma C criterion), replacing 220 blocks per type; (ii) row leftover pairs with a
  difference too large for the top interval are sent back to the singleton matching. Construction
  now verified at n = 8000, 10000, 14000..28000, 40000, 100000 (and 32000..120000 step 4000).
  Below 8000 it fails (no free rough cell near the top). Sweep 8000..60000 step 53 started.
- M2 sweep 8000..60000 step 53 done: 939/982 OK; all 43 failures at n ≤ 18706, every sampled n
  in 18759..59963 OK. Provability analysis (`research/threshold_plan.md`, "G1 findings"): the
  difference matching has no useful worst-case bound; the provable variant (rough partner pairs)
  needs A ≳ 5·10⁵ with crude bounds. Gate G1 reached: decision on (b) per-n light certificates vs
  sharper worst-case lemmas.
- Idea M3 (class-free exponent partition): sort E, pair consecutive elements, group by gap
  (gaps ≤ 10), join equal-gap pairs into squares. Measured at n = 2000..50000: 2–8 leftover pairs,
  only 58–273 squares without an equal-shape twin, against 283–7117 AB gadgets
  (`research/scratch/m2/gap_pairing.py`). Rough provable threshold n ≈ 3·10⁴ (√N bound on
  irregular squares), floor ≈ 10⁴ (top-interval ladder). Details: `research/threshold_plan.md`.
- Owner approved the M3 prototype; an Opus sub-agent is building it in `research/scratch/m3/`
  (construction, sweeps, provable-threshold report). Prompt for the owner's local background agent
  (certificates 1001..10000 on branch `cert/finite-range`, compact format, separate Lake library):
  `research/local_agent_cert_prompt.md`.

## 2026-12-06 — M3 prototype: works from n = 5198, provable from n ≈ 8909

- Sub-agent report saved as `research/scratch/m3/REPORT.md` (supervisor spot-checked the sweep
  tallies, the threshold scan and four fresh runs). M3 = base layout unchanged; exponents sorted,
  paired consecutively, grouped by gap; leftover pairs patched by fixed windows in the top
  interval; a nested ladder in the top interval makes the e1 multiset complete with sum ≥ every
  coefficient; all AB gadgets absorb; non-AB pairs take equal-shape twins.
- CHECKED: every n in [5198, 14000]; samples to 198901. Provable (paper): n ≥ 8909 with sharper
  layout facts, n ≥ 27850 with today's Lean layout facts. Gate G1 passed; G2 (Lean) started.

## 2026-12-06 — `layout` prerequisite lowered from 10⁶ to 42000; first two M3 Lean lemmas

- Owner's question: does the M3 figure n ≥ 8909 account for `layout`'s hypothesis `10 ^ 6 ≤ n`?
  **No.** REPORT.md's "n ≥ 27850 with today's Lean layout facts" did not either: both assumed the
  layout size facts at n where Lean does not yet prove them.
- Experiment (recompile of the unchanged proof): `layout` compiles with `41821 ≤ n`, fails at
  41820. The single binding step is `103 A ≤ 100 (2n − j)`, from `gcount_linear`
  (104 A − 81200 ≤ 800 · gcount; 49 fixed tiles, worst-case rough-count error ≈ 101.5 gadgets).
  Everything else in `layout` needs only 1 ≤ G, 20 < A, A + 200 < 2n − j, 2n ≤ 2A + 26.
- Library changed: `layout (hn : 42000 ≤ n)`, `power_products_of_polylog … ∀ n ≥ A₀ + 42000`,
  `power_products_ge : ∀ n ≥ 2⁵⁶ + 42000` (kept positivity of the polylog term for `omega`).
  `scripts/check.sh` passes.
- Consequence: an M3 theorem built on today's `layout` has threshold max(M3 conditions, 42000).
  Getting to n ≈ 8909 needs a new layout statement for 8909 ≤ n < 42000 (sharp size facts; a
  monotone grid check of exact `gcount r A`, or a sharper `gcount_linear`). Added to the proof
  document's dependency map (sub-agent briefed).
- M3 Lean lemmas by sub-agents, moved into the library after check: `PowerProducts/GapPairing.lean`
  (`gap_pairing`, `gap_pairing_bound`), `PowerProducts/Twinless.lean` (`twinless_sum_bound`,
  `twinless_count_bound`, `twinless_count_lt`, `hull_packing`, `two_mul_sqrt_le`,
  `complete_append_of_suffix`, `complete_append_of_le`, `exists_signs_append_of_le`).

## 2026-12-06 — M3 proof document written; threshold n₀ = 8462 (paper), audit started

- `research/m3_proof.md` (sub-agent; scripts in `research/scratch/m3/proof/`). Paper threshold
  A₀ = 16122, n₀ = 8462; binding: twin supply (T), room (R) close behind (fails alone to A = 16055).
  Checked numerically for every A in [16122, 400000]; above 400000 on paper only (§4.3).
  Theorem threshold = max(M3 conditions, layout prerequisite); Lean `layout` is still n ≥ 42000.
- Owner's simplification adopted (Lemma 11): C1 stays 11; the exceptional coefficient (11..20)
  comes only from the unique big-gap patch square and is appended after the ordinary coefficients
  (`complete_append_of_suffix`). Old threshold with C1 = 21: A₀ = 17824 (n₀ = 9350).
- Corrections to the prototype: patch region worst case 108 (not 104); extra twinless squares 19
  (not 46); target table (310, 221, 105, 93). REPORT.md's "A ≥ 1.899n" is not provable as stated
  and not needed; M3 needs room (hi − A − 100 ≥ ladder length) and an upper bound on hi, not
  103A ≤ 100(N − j).
- Open: `twinless_count_bound` is too weak (gives (T) only from A = 31330); a lag variant is
  needed (sub-agent started, `research/scratch/m3/lean/TwinlessLag.lean`). Layout facts for small n:
  sub-agent on `LayoutLow.lean` (owner's route: 49 fixed + 100 T0 tops in `gcount_linear` plus
  interval certificates; document's route: 61-interval grid over 112 tops + upper bound L3).
- Independent audit of the proof document started (`research/audit_m3/`). Bulk formalisation
  waits for its verdict.

## 2026-12-06 — LayoutLow and TwinlessLag moved into the library (layout prerequisite now n ≥ 8462)

- `PowerProducts/LayoutLow.lean` (from `research/scratch/m3/lean/`): `layout_low (n) (hn : 8462 ≤ n)`
  — Lemma B plus the layout facts M3 needs, as one existential: `16122 ≤ A`, the exact identity
  `2n − coreJ r + 4·coreT r = 8·gadgetCount A`, `RoomOK A (2n − coreJ r)`, the upper bound
  `100000·(2n − coreJ r) ≤ 107346·A + 34200000`, and `layout`'s conclusion without
  `103A ≤ 100(N − j)`. Ingredients: `layout_m3` (layout with room as hypothesis),
  `gcount_add_coreT` (exact core term), `gcount_upper` and `hi_upper` (upper bound on hi from a
  50-vector list), `gadgetCount_eq_gcF` (exact count for A ≤ 40000 via 99 certified tops and an
  inclusion–exclusion Φ), `room_all` (44 monotone grid intervals on [16122, 40000] with exact
  counts at both ends, then `gcount_linear` above 40000), `A_ge_of_count`. Stored tables ≈ 2.5 KB.
  The layout prerequisite of the M3 theorem is now n ≥ 8462 in Lean (was 42000) and no longer
  binds.
- Owner's alternative route (49 fixed + 100 T0 tops in a linear bound) checked: slope 1.0477163
  confirmed; crossover ≈ 773,700 with the exact core term (≈ 809,000 with the −16 lemma), not
  700,000; ≈ 1324 intervals; it needs the exact core term to start at 16920. The grid route was
  chosen because the facts M3 actually needs only require a grid to 40000.
- Room with the closed-form ladder bound `Dbar` holds pointwise from A ≥ 12810, so (R) is not
  near-binding in this form; (T) twin supply is the binding condition at A₀ = 16122. Downstream
  obligation: prove ladder length ≤ `Dbar(NEED)` for the NEED range used (`RoomOK` uses the
  regime-1 formula for every NEED).
- `PowerProducts/TwinlessLag.lean`: lag variant of the twinless count (`LagWindow`,
  `lag_twinless_bound`, `lag_twinless_bound_int`, `lagWindow_D` for the residue sets D_g,
  g = 1..10, tables kernel-checked by `table_D`), exact bound (`exact_twinless_bound`,
  `twinless_D_exact`), odd-key subadditivity (`card_oddKeys_flatten_le`,
  `length_eq_card_oddKeys`). Deviations from `research/m3_proof.md`: the window hypothesis in
  §2.5 / node K is false as written for g = 6..10 (windows must start at g + 1; constant
  E = e + 210 − d); the lag bound alone gives (T) only from A = 16570, so A₀ = 16122 needs the
  exact bound on [16122, 16817].
- Integration: files moved unchanged except the TwinlessLag header ("Scratch formalisation" →
  "Formalisation"); no name clashes. `scripts/check.sh` passes. Build time (single file,
  `lake env lean`, 4 cores): LayoutLow ≈ 29 s, TwinlessLag ≈ 64 s.

## 2026-12-06 — M3 audit result, document repaired, Lean interfaces (sub-agent)

- **Audit of `research/m3_proof.md`** (`research/audit_m3/findings.md`, independent sub-agent):
  no fatal error. 237/237 independent end-to-end checks (own verifier) in [8462, 60000];
  n₀ = 8462 reproduced (A(8461) = 16098, A(8462) = 16122); repairs R1–R11 (4 REPAIR statements/
  plans, the rest minor).
- **Document repaired** (all of R1–R11, list in its new section "Changes after audit"): L0
  states the swap structure (R1, A ∈ Add, fixes R2); Lemma 6 uses `gp_aux` (R3); the "exact
  layout" figures were a fixed-tops-only bound: true room margin at A₀ is 202, (R) fails last at
  12761, so D2 could reach n ≈ 6700 (re-decided: still not included) (R4); exact K_g needed on
  [16122, 16817], lag alone gives 16570 / n₀ = 8690 (R5); exact n₀ via `A_ge_of_count`, not L3
  (R6); ladder bounds D̄, n̄sq valid for every NEED and monotone, regimes 2–3 dropped (R7);
  numeric slips (R8); small items (R9); anchored lag windows, E = e + 210 − d (R10); §3 now
  reports the layout facts as PROVEN (`layout_low`), §6 rewritten (R11).
- **New finding:** the count "≤ 2 non-block squares above Atop" (twinless constant 19) needs
  clause 6 of `gp_aux` (leftover below all squares of its gap); the corollary `gap_pairing`
  drops it and would give 20, losing A₀ = 16122 (margin 0 there). Also a name clash for the
  library move: `oddKeys` in scratch `WindowsTargets.lean` vs `TwinlessLag.lean`.
- **Lean interfaces** `research/scratch/m3/lean/Interfaces.lean` (compiles, no sorry, standard
  axioms): `LayoutM3eSpec` (checked to be exactly the type of scratch `layout_m3e`),
  `LadderSpec`, `WindowSpec`, `TargetSpec`, `XSpec`, `TwinLowSpec`, `TwinHighSpec`, `ZSpec`;
  `NumSpec` and the composition `m3_of_specs : LayoutM3eSpec → XSpec → TwinSpec → ZSpec →
  ∀ n ≥ 8462, Nonempty (Solution n)` are PROVEN. Threshold unchanged: n ≥ 8462 (fallback 8818).

## 2026-12-06 — M3 interfaces, LayoutM3 (L0+E) and WindowsTargets (W, T) moved into the library

- **Moved** (`git mv`, proofs unchanged): `research/scratch/m3/lean/Interfaces.lean` →
  `PowerProducts/M3Interfaces.lean` (namespace `PowerProducts.M3I`),
  `research/scratch/m3/lean/LayoutM3.lean` → `PowerProducts/LayoutM3.lean` (`layout_m3x`,
  `layout_m3e`, `expList_facts`, `sorted_gaps`), `research/scratch/m3/lean/WindowsTargets.lean` →
  `PowerProducts/WindowsTargets.lean` (nodes W and T). Header comments updated (no longer
  scratch); one comment in M3Interfaces reworded because the placeholder scan of `check.sh` matches
  the word for a proof placeholder even inside a doc comment. No name clashes with the library
  (the earlier `oddKeys` clash was already gone).
- **Deduplication:** the verbatim copy of `sqP`, `SqN`, `nonBlk`, `WindowSpec`, `defX`,
  `TargetSpec` in namespace `WTI` is deleted. New file `PowerProducts/M3Specs.lean` (imports
  M3Interfaces, LayoutM3, WindowsTargets; acyclic) proves the interface statements directly:
  `layoutM3eSpec : M3I.LayoutM3eSpec := layout_m3e`, `windowSpec : M3I.WindowSpec`,
  `targetSpec : M3I.TargetSpec` (proofs as before with `WTI.` → `M3I.`; `defX_eq_sDef` moved
  along). All standard axioms; `scripts/check.sh` passes.
- **Consequence:** `M3I.m3_of_specs` is PROVEN in the library, so the M3 theorem
  (`∀ n ≥ 8462, Nonempty (Solution n)`) now reduces to `M3I.XSpec`, `M3I.ZSpec` and
  `M3I.TwinSpec` (= G-T `TwinLowSpec` + closed form `TwinHighSpec`, via `twinSpec_of`), with
  `LadderSpec`, `WindowSpec` (proven), `TargetSpec` (proven) as inputs of X / Z.
- **W/T facts now in the library:** 35 double + 10 odd windows (kernel-checked once at offset 0,
  translated); worst-case patch 108 attained at gaps [1..9, 19] (`patchLen_worst`), 2816
  configurations checked (`cfg_all`); target table (310, 221, 105, 93) over the 45 non-AB types
  from the 46 non-AB fixed tiles (`tile_type_facts`, `tgt_table`, `target_bound_ty`).
- Build time of the four modules (`lake build`, 4 cores): M3Interfaces ≈ 9 s, LayoutM3 ≈ 11 s,
  WindowsTargets ≈ 21 s, M3Specs ≈ 5 s (≈ 46 s total, ≈ 33 s wall).

## 2026-12-06 — Ladder (node N) and TwinGrid (G-T, F-(T)) moved into the library; LadderSpec corrected

- **Moved** (`git mv`): `research/scratch/m3/lean/Ladder.lean` → `PowerProducts/Ladder.lean`,
  `research/scratch/m3/lean/TwinGrid.lean` → `PowerProducts/TwinGrid.lean`. Header comments
  updated; no name clashes with the library (grep over every def/theorem/abbrev/structure name).
  `PowerProducts/M3Specs.lean` imports both and adds `ladderSpec : M3I.LadderSpec`
  (`:= ladderSpec_gt`) and `m3_of_xz : M3I.XSpec → M3I.ZSpec → ∀ n ≥ 8462, Nonempty (Solution n)`
  (`m3_of_specs layoutM3eSpec · twinSpec ·`). `twinLowSpec`, `twinHighSpec`, `twinSpec` stay in
  TwinGrid.lean (not restated). All standard axioms; `scripts/check.sh` passes.
- **Ladder:** `ladder_exists` (Lemma 5): instead of the document's regime table, the invariant
  `c ≡ 0 (mod 4), 476 ≤ c, 12179 + 119 (c − 476) ≤ S` of the states after the first max rung
  (equality at (476, 12179); max rungs preserve it since 476 j ≤ j (c + 2j)) gives
  `D ≤ Dbar NEED` with the regime-1 closed form in all regimes. `ladder_exists_mono` is R7
  (D ≤ Dbar NEED', nsq ≤ nsqBar NEED' for NEED ≤ NEED').
- **Interface correction (approved by the supervisor):** `M3I.LadderSpec` was false for this
  design at the single value NEED = 12179: the spec asked Σ Q ≥ NEED with D ≤ Dbar 12179 = 476,
  i.e. 42 squares, whose Q's sum to at most 12178 (the document's Lemma 10 needs only
  Σ Q + 1 ≥ NEED, which the rung-0 1 supplies). It now reads `∀ NEED, 12179 < NEED → …` (body
  unchanged). Harmless: the only consumer X uses NEED ≈ 0.88 A ≥ 14000; `m3_of_specs` does not use
  LadderSpec directly. (Scratch `ExpPartitionM3.lean` uses `LadderSpec` as a hypothesis and must
  supply `12179 < NEED` when it applies it.)
- **TwinGrid:** `twinLowSpec` on the 4 intervals [16122,16183], [16184,16279], [16280,16493],
  [16494,16817] (exact greedy K_g), margins 0, 0, 0, 7 (threshold A₀ = 16122 exact).
  `twinHighSpec` without square roots: from the lag bound `105 k² − β_g k ≤ d_g s` and
  (k − u_g)² ≥ 0 at fixed u = (165, 163, 161, 159, 157, 152, 82, 64, 36, 20),
  `k (210 u_g − β_g) ≤ d_g s + 105 u_g²`, so (T) becomes linear in A (slope 0.0365), holds from
  A ≥ 16864, proved by `linarith` from 16900 and one exact interval on [16818, 16899] (margin 25).
  This replaces the document's κ/Γ closed form.
- **Consequence:** the M3 theorem (∀ n ≥ 8462) now reduces to `M3I.XSpec` and `M3I.ZSpec` only.
- Build time (`lake build`, single module): Ladder ≈ 6.5 s, TwinGrid ≈ 9.4 s, M3Specs ≈ 5.1 s
  (was ≈ 5 s), M3Interfaces ≈ 5.6 s (unchanged).

## 2026-12-06 — Node X (`exp_partition_m3`) PROVEN; only Z remains for M3

- `PowerProducts/ExpPartitionM3.lean` (sub-agent): `xSpec_of (hL : LadderSpec) (hW : WindowSpec) :
  XSpec` and `xSpec : M3I.XSpec`. Cut-off B = hi − D (room gives B ≥ A + 100 ≥ Atop); `gp_aux` on the
  elements of E up to B, keeping its clause 6; leftovers to `WindowSpec` (parity of leftover gaps
  from |L| ≡ 0 mod 4 and the even number of odd cells in (B, hi]); twinless count ≤ Σ k_g + 18
  (≤ 3 irregular gap squares, ≤ |LP| + 5 ≤ 15 window shapes); admissibility of q via `inR_iff`.
  k_g = number of distinct shapes of regular gap-g squares (≥ the odd-multiplicity count; harmless,
  `TwinSpec` bounds every k with a `HullFit`). X's NEED > 12179 always (restricted LadderSpec OK).
- `scripts/check.sh` passes. With `m3_of_xz`, the M3 theorem (all n ≥ 8462) now depends only on
  `M3I.ZSpec` (balance, sub-agent at work).

## 2026-12-06 — Milestone M3: Lean proves the conjecture for every n ≥ 8462

- Node Z (sub-agent): `PowerProducts/LemmaZM3.lean`, `lemmaZ_m3 : M3I.ZSpec` exactly as stated, no
  extra hypotheses (Lemma 11 `signs_small` via `complete_append_of_le`/`complete_cons`; `absorb_m3`
  adapted from M1's `absorb_all` with `plus_gadgets`, `parity_fix`, `absorb`; `gad_split` with
  `lz_extract`, `exists_key_pairs`; `twin_count` with the odd-key lemmas; (T) gives exactly
  #twin pairs ≥ #non-AB pairs). Reuses the certified M1 balance library throughout.
- `PowerProducts/M3.lean`: **`power_products_ge_8462 (n) (hn : 8462 ≤ n) : Nonempty (Solution n)`**
  = `m3_of_x xSpec`. `scripts/check.sh` passes; axioms propext, Classical.choice, Quot.sound.
- Threshold history: 2⁵⁶ + 10⁶ (M1) → 2⁵⁶ + 42000 (layout bound) → 8462 (M3). The audited paper
  threshold n₀ = 8462 is exact for this design ((T) margin 0 at A₀ = 16122).
- Remaining for the full conjecture: per-n Lean certificates for 1000 < n < 8462 (cube pipeline,
  branch `cert/finite-range`) and `Main.lean` combining `solution_of_le_1000`, the certificate range
  and `power_products_ge_8462`.

## 2026-12-06 — W1 route at n ≥ 5214 wired (handoff)

`LayoutW 5214 10010 412` proven (w0/layout c86f46d); `w1_5214` composes it with LadPick,
TwinCount, NumW and ZSpecW (m4/structure 6188c67). Stage-1 twin bound TB(10010) = 470 needs a
premise (twinlessNB Rest + 91 ≤ |Rest|) that W1 discharges from gadget counts (margin 217). H1's
negative result: nothing worst-case provable below n ≈ 3400. Fill below A for room 210 via
5-runs of class-run cells in E (≥ 67 per 5%-interval, 55 needed). See the handoff table in PROGRESS.md.

## 2026-12-06 — M4 stage 1 in the library: Lean proves the conjecture for every n ≥ 6698

- Copied from `m4/lean` a1fa62b (`research/m4/lean/M4/*.lean`, unchanged except imports
  `M4.X` → `PowerProducts.M4.X`) into `PowerProducts/M4/`: `Quads`, `Interfaces`, `Ladder`,
  `Layout`, `XSpec`, `Twin`, `TwQ`, `LemmaZ4`; the headline in `PowerProducts/M4.lean`:
  **`power_products_ge_6698 (n) (hn : 6698 ≤ n) : Nonempty (Solution n)`**
  = `M4I.m4_of_specs layoutSpec4 xSpec4 twinSpec4 twQSpec lemmaZ_q_m3`. No namespace clashes
  (`M4Q`, `M4I`, `M4L`, `M4Lay`, `M4X`, `M4T`, `M4Z`, `M4ZQ` are new). Picked up by the
  `PowerProducts.+` glob. `scripts/check.sh` passes; axioms propext, Classical.choice, Quot.sound.
- Threshold history: 2⁵⁶ + 10⁶ (M1) → 2⁵⁶ + 42000 → 8462 (M3) → 6698 (M4 stage 1).
  `PowerProducts/M3.lean` is unchanged (regression baseline).
- Remaining for the full conjecture: per-n certificates for 1001 ≤ n ≤ 6697
  (`research/local_agent_cert_prompt.md` updated) and the final `Main.lean`.

## 2026-12-06 — W1 in the library: Lean proves the conjecture for every n ≥ 5398

- Copied from `m4/structure` 4e49d07 (`research/m4/structure/lean/`) into `PowerProducts/W1/`:
  pinned copies `LayoutW1`, `TwinW1`, `RunTable`, `ERun`, `FloatLadder`, `PoolLadder` and the W1
  chain `W1Interfaces`, `W1U`, `LadW1`, `W1Closed`, `W1Final`. Changes: imports renamed to
  `PowerProducts.W1.*`, `#print axioms` lines dropped, one comment updated; proofs unchanged.
  `CellsP` and `TopSeed` are not imported. None of the pinned copies duplicates a library module
  (namespaces `W1L`, `M4W`, `FLD`, `ER`, `FL`, `PL`, `W1` are new), so no renaming was needed.
- Headline `PowerProducts/W1.lean`: **`power_products_ge_5398 (n) (hn : 5398 ≤ n) : Nonempty
  (Solution n)`** = `W1.power_products_ge_5398` (W1 for 5398 ≤ n < 6698 with
  `LayoutW 5398 10332 457`, `ladPickU_33`, `M4W.twinCountQ`, `numWU_q`, `lemmaZ_q_m3`;
  `power_products_ge_6698` above). Picked up by the `PowerProducts.+` glob. `scripts/check.sh`
  passes; axioms propext, Classical.choice, Quot.sound.
- Threshold history: … → 8462 (M3) → 6698 (M4 stage 1) → 5398 (W1). M3.lean and M4.lean unchanged.
- Remaining for the full conjecture: per-n certificates for 1001 ≤ n ≤ 5397
  (`research/local_agent_cert_prompt.md` updated) and the final `Main.lean`.

## 2026-12-06 — The Power Products conjecture is proven in Lean

`PowerProducts.power_products_proven : PowerProductConjecture` (`PowerProductsFinal.lean`).
Finite part: `solution_of_le_5397` from Hermes's `cert/finite-range` (68e38cf; 4397 per-n
certificates for 1001..5397, 797 cube-gadget and 3600 square-design, chained in `Certs/UpTo.lean`)
plus `solution_of_le_1000`. General part: `power_products_ge_5398` (master 825cfca).
Integration on `integrate/final`. The first clean build failed only at the final module:
`Certs/Decode.lean` and `PowerProducts/Gadget.lean` both defined `PowerProducts.rough` (first
rename to `roughB` clashed with `TwinlessLag.lean`; now `certDecodeRough7`). `Certs/W0_3000.lean`
(unused, duplicate `certified_n_3000`) removed. Clean build of 5ba90de from a fresh clone:
2 h 11 min, peak 9.9 GB system memory with 4 parallel Lean processes; check_final.sh, check.sh,
check_certs.sh pass; axioms propext, Classical.choice, Quot.sound. Write-up: FINAL_PROOF.md.

## 2026-12-20 — Paired fives proposed for M4

Recorded the [sum exchange](research/beautiful/PAIRED_FIVES.md) and its worked
example. The local argument is PAPER pending Lean verification. Global coverage
and the cost to the balancing bank remain OPEN. No proof changes.

## 2026-12-21 — Explainer master cut stitched

Stitched the 21 scene preview files (S02+S03 combined) into `output/PowerProducts_explainer_1080p.mp4`
(1920x1080, 60 fps CFR, H.264 High, AAC 48 kHz stereo, +1 dB uniform gain, chapters, faststart):
21:50.883, 143 MiB. Script timing totals 22:33; 20 of 21 segments deviate >1 s (total -42.1 s);
all inputs present and valid. Script `video/stitch_master.py`, notes `video/STITCH_NOTES.md`.
Master and contact sheet are gitignored under `output/`.
