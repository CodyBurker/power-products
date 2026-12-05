# Power Products: proof draft for all large n (computer-assisted)

Status: DRAFT (2026-12-05, morning). This document states the lemmas behind the construction of
`research/proof_outline.md` and proves the combinatorial ones. The counting inequalities are
verified by the scripts named at each step: exactly per n on [7.7·10⁴, 1.2·10⁶] (both scans
done or finishing), on A-intervals for A ∈ [1.5·10⁶, 10¹²], and analytically for A ≥ 10¹².
Two independent audits of the checkers and tables are in `research/scratch/AUDIT_checkers.md`
and `AUDIT_tables.md`; all findings are acted on. Lean-verified: the gadget identity
(`PowerProducts/Square.lean`), Lemmas C, R and Z* (`PowerProducts/Complete.lean`) and Lemma H
(`PowerProducts/Holes.lean`).

Notation: N = 2n. A square is a 4-set {x, x+p, x+q, x+p+q} with 1 ≤ p < q (written (x, p, q)).
A number is 7-rough if it is coprime to 210, and 7-smooth if all its prime factors are ≤ 7.
Ψ(x) = #{7-smooth s ≤ x}. Φ(x) = #{7-rough k ≤ x}; sup_{x ≥ 0} |Φ(x) − 8x/35| = 53/35 ≈ 1.51429 (exact; audit/capacity).

## 1. Reduction: gadgets and the defect

A tile τ = (s₁, s₂, s₃, s₄) of 7-smooth numbers with s₁s₄ = s₂s₃ ... (see
`research/square_architecture.md`). A gadget is a tile with a 7-rough multiplier k (cells s_i·k)
together with an exponent square (x, p, q), placed so that the two sides receive
s₁k^x · s₄k^{x+p+q} and s₂k^{x+p} · s₃k^{x+q} (or an orientation of this). The k-parts cancel,
and the 7-smooth parts leave a defect P·u + Q·v ∈ ℤ⁴. Here u, v are the gadget's two directions
(exponent-vector differences of the tile) and P = ±p, Q = ±q, with signs and the swap p ↔ q free.
The gadget identity and the defect calculus are PROVEN in Lean (`PowerProducts/Square.lean`):
**if the bases partition into gadgets, the exponents E into squares, and the total defect
is 0, the arrangement is a solution.** So it suffices to:
(B) choose the bases, (E) partition E into squares, (Z) choose the assignment and signs.

## 2. The bases (B)

Hybrid tiling (`data/tilings/hybrid_S1000.json` plus T0 tiles {s, 2s, 3s, 6s} for
s = 4^a 9^b 5^c 7^d > 1000). Every 7-smooth number lies in exactly one tile, and
min τ / max τ ≥ 1/6 for every tile. Gadgets (τ, k), k 7-rough, ordered by max cell max(τ)·k
(these are distinct). Take the first G = (n − |core|)/4 (excluding the core's own k = 1
gadgets); A is the max cell of the last one. A fixed core per n mod 4 (`data/tilings/cores.json`)
takes care of n mod 4. If #odd(E) is odd, the last gadget is replaced by the first later
gadget of the other cell parity (the *parity swap*).

**Facts.**
* (B1) E ∩ [1, A] = ⊔_s s·K_s up to ≤ 15 perturbed cells. The perturbed cells are:
  * the 4 cells of the removed gadget and ≤ 4 of the new one;
  * ≤ 7 elements of E in (A, A + 8) bypassed by the choice of M, see §3.

  Here K_s = {k 7-rough : A/max τ(s) < k ≤ A/s} and τ(s) is the tile of s. Proof: a cell s·k
  (s smooth, k rough) is a base iff its gadget (τ(s), k) has max cell ≤ A.
* (B2) every element of E below A lies in (A/6, A], because min τ / max τ ≥ 1/6.
* (B3) |I| = N − A − j ≥ 0.0427 N for n ≥ 6000. This is exact for n ≤ 10⁶
  (`capacity_check.all_n`); analytically,
  G(A) = (8/35)·A·Σ_{max τ ≤ A} 1/max τ + O(#tiles).

**Lemma P (perturbation accounting).** Call the configuration with no parity swap and
M = A + 1 *ideal*. The actual E ∩ [1, M) differs from the ideal one in ≤ 15 *perturbed cells*,
each in one class s·K_s or in the rough set (s = 1):
* (P1) the removed gadget gives its 4 cells back to E. Its max cell is A, so each cell s·k₀ has
  k₀ = A/max τ(s) = ρ_{i0−1}, the rough number just below K_s: a new bottom element of class s,
  and the whole class switches phase. The max cell itself forms the new class {A}; the rough
  cell, if any, is not in a class s ≥ 2. So ≤ 3 bottom insertions.
* (P2) the new gadget (τ′, k′), max τ′·k′ > A, takes ≤ 3 cells ≤ A out of E (its max cell is
  > A): ≤ 3 deletions.
* (P3) the ≤ 7 elements of E in (A, M) join the class of their smooth part, at the top
  (they exceed every ideal element, all ≤ A).

Consequences, each used by a checker:
* (Pa) |S| ≤ |S_ideal| + 11·15 + 3 ≤ |S_ideal| + 198. A class s only produces differences s·g
  with g in the 7-rough gap set {2, 4, 6, 8, 10}. Changing the class changes its own parity (one
  singleton) and the parity of ≤ 5 difference multiplicities (≤ 2 singletons each). The other
  classes' pairings are untouched (classes are paired independently, then merged per
  difference). The + 3 is the parity padding of Step 2.
* (Pb) T0-min singletons: no perturbed cell joins a class {s} with s a T0-min in (A/5, A]. For
  (P3): x = s·k > A with k ≥ 7 gives x > 7A/5 ≥ M. For (P1): k₀ = 1 would mean max cell 6s > A,
  and k₀ ≥ 7 gives 6s·k₀ > A. Only (P2) with k′ = 1 and τ′ = τ(s) deletes one. The other cells
  2s, 3s, 6s of a T0 tile are not T0-mins, and a fixed tile contains no T0-min (> 1000). So the
  swap deletes ≤ 1 T0-min singleton (Lemma D).
* (Pc) rough cells: ≤ 15 cells change; they are counted among the removed cells H of the row
  loss in Lemma W (1.5 each).
* (Pd) big squares. Lemma N counts *every* g-pair a of a class as a potential lower pair, with
  span ≤ s·(distance to the next g-pair of the same class). That holds whatever the phase of the
  merged list of difference s·g, so a perturbation never matters through the merged lists. It
  matters only through the class's own pairing: above a perturbed cell the class may switch
  phase. (i) Count the pairs of both phases for the perturbed classes; the checker takes the 16
  largest such excesses, and ≤ 13 classes are perturbed. (ii) Lower pairs whose span neither
  the both-phase count nor the ideal-phase `last` test certifies (audit
  `research/scratch/AUDIT_tables.md` item 1):
  * a deletion: ≤ 5 last pairs below the switch (one per gap; the other phase may have no
    g-pairs at all, e.g. odd parity has no gap 8 or 10), + 1 crossing pair (gap
    GAP[j−1] + GAP[j], outside the 5 gaps), + ≤ 2 last pairs of the other phase at the class
    top: ≤ 8;
  * a bottom insertion: the new bottom pair (ρ_{i0−1}, ρ_{i0}), outside [i0, i1), + ≤ 2 last
    pairs after the switch: ≤ 3;
  * a top insertion: a possible new top pair + ≤ 1 last pair: ≤ 2.
  Total ≤ 3·8 + 3·3 + 7·2 = 47 ≤ 80 (`z_check.nbig_bound`; `grid_check` counts both phases
  and `last` for every class, plus 80). Empirically, at 60 real constructions (35 with a parity
  swap) the total excess over the ideal-phase count is ≤ 27.
* (Pe) E1 partners. Only rough perturbed cells matter: x and x ± 210 have the same gcd with 210,
  so a non-rough change never touches a rough row. Each gadget has exactly one rough cell (the
  one with smooth part 1, in the tile of 1), so (P1) and (P2) give ≤ 2 rough changes. (P3) only
  adds free rough cells at the top of rows. That keeps isolation, and the ideal count already
  treated those places as "outside". A rough change blocks ≤ 3 cells (itself and its two row
  neighbours), each excluding ≤ 2 values of o: ≤ 2·3·2 = 12 per change, hence the `− 24`.

## 3. The exponent partition (E): class scheme (`class_scheme.py`, PROOF = True)

M := the least m ≥ A + 1 such that m, …, m + 7 ∈ E (B3 and the sparsity of base cells above
A make M ≤ A + 8 + O(1)). Set I = [M, top] ∩ E, where top = max E. The holes of I (non-elements)
are the ≤ 3 cells of the new gadget above A, pairwise ≥ 7 apart.

**Step 1 (classes).** For each smooth s ≥ 2, pair the sorted class s·K_s consecutively,
bottom up. If the class is odd its top element is a singleton. All pairs (a, a+d) of all
classes are grouped by d. Within each d, sort by a and join consecutive pairs two by two into
the square {a, a+d, b, b+d}. If the count is odd, the top pair is dissolved into 2 singletons.
Let S be the set of singletons.

*Lemma S.* |S| ≤ 3Ψ(A) + 3 in the ideal configuration, and ≤ that + 11·(#perturbed cells)
in general.
*Proof.* Odd classes ≤ #classes ≤ Ψ(A). Leftover differences are distinct 7-smooth numbers
d < A, so there are ≤ Ψ(A) of them, each giving 2 singletons. A perturbed cell changes its
class's parity (±1) and shifts the pairing above it, which flips the parity of at most 5
difference multiplicities (gaps g ∈ {2, 4, 6, 8, 10}; d = s·g) (±10). ∎

**Step 2 (parity).** |E| ≡ 0 (mod 4) and #odd(E) is even. Every square has an even number of
odd elements (x + (x+p+q) ≡ (x+p) + (x+q)). So, after adding ≤ 3 of the lowest elements of I
to S, both #even(S) and #odd(S) are even.

**Step 3 (E1: partners).** Pair S (`class_scheme.pair_singletons`): evens first, then odds,
each sorted, consecutively, but never at distance 210 (then take the next one). If the last pair
of a parity would be (u, u + 210), re-pair it with the previous pair (p, q) as
(p, u), (q, u + 210) or (p, u + 210), (q, u). The first fails only if p = u − 210, the second
only if q = u − 210, so one of them works (≥ 4 elements of each parity, Lemma D). Every pair
then lies within 4 consecutive same-parity elements of S. For each pair (e, e + D) choose a partner pair
(o, o + D) of isolated free rough cells, o ∈ [⌊A/6⌋ + 1, M − D). A cell is isolated if its
row neighbours x ± 210 are free rough cells, or lie outside (A/6, M). The square is
{e, e+D, o, o+D}.

*Lemma E1.* Every pair difference D is even (the two singletons have the same parity). Then such
partners exist for all pairs processed in order, if
15⌊(M − α − D_max)/210⌋ > 12·(#pairs) + 24 (α = ⌊A/6⌋ + 1).
(The hypothesis "D even" is needed: for odd D there are no o with o, o + D both odd. Pointed out
by the independent audit, `origin/audit/e1:REPORT.md`, which also confirms the count 15 is
attained, at D = 2, and that the 12i over-count is valid.)
*Proof.*
* The number of o in [α, M − D) with o and o + D both 7-rough is ≥ 15⌊(M − α − D)/210⌋. In each
  period of 210, #{r : r and r + D coprime to 210} = ∏_{p ∈ {3,5,7}} (p − 1 − [p ∤ D]) ≥ 1·3·5,
  since D is even.
* Before pair i, 2i cells are used. The blocked cells (used, or a row neighbour of a used cell)
  number ≤ 6i, and each blocked cell excludes ≤ 2 values of o (o = v or o + D = v).
* The remaining candidates are isolated (their neighbours are rough and free), so removing them
  only creates row gaps of 420. ∎

*Lemma D (pair distances).*
* A T0-min s ∈ (A/5, A] forms the class {s}, because k ∈ (A/(6s), A/s] ⊂ (0, 5) forces k = 1.
  So s is a singleton.
* The parity swap deletes at most one of these: only the new gadget can contain such an s as a
  cell, and the removed gadget's cells never fall into such a class.
* Let T = {⌊A/6⌋} ∪ {T0-mins in (A/5, A] of one parity} ∪ {A + 12} (all singletons lie in
  (A/6, A + 12]: M ≤ A + 9 and the ≤ 3 parity elements are ≤ M + 2), and g = the largest
  two-step gap of T. Require ≥ 4 T0-mins per parity. The singletons of that parity contain T
  minus ≤ 1 point, so 4 consecutive ones span ≤ a 3-step gap of T minus a point, which is
  ≤ a 4-step gap of T ≤ 2g. So every D ≤ 2g.
* For x ≥ 10⁵, same-parity T0-mins have consecutive ratios ≤ 1.1023 and two-step ratios
  ≤ 1.2003. This is a finite check on [10⁵, 9·10⁵] (odd) and [10⁵, 5·10⁵] (even); the sets are
  closed under ×9 (and ×4). Hence g ≤ 0.2004A and D ≤ 0.401A. ∎
  Exact check, with the induction written out: `t0_ratio_check.py` (sup ratios 1.10229 and
  1.20027 odd, 1.0889 and 1.1062 even; log `data/explicit/t0_ratio_check.log`).

Check: `singleton_count.e1_check_robust` (exact per n, slack for the perturbations),
`grid_check.py`, `tail_check.py`.

**Step 4 (rough rows).** The remaining rough cells in (A/6, M) are paired within each residue
row mod 210, consecutively. Isolation means only differences 210 and 420 occur. Pairs are
grouped by difference as in Step 1. T := the top cells of odd rows plus the ≤ 2 leftover pairs.
*Fact.* Every T cell is within 420 of M. If a removed partner cell x was a row top, then x − 210
is free and not isolated afterwards, so it is never removed.

**Step 5 (top interval; Lemma H).** If |T| ≥ 8 the T cells are paired at half offset, giving
differences ≥ 8 (rough numbers differ by ≥ 2). Each T pair (y, y + D) gets a partner pair
(t, t + D) in I, at distance ≥ 7 from all holes and within [lo + 3, top − 3]. If |T| < 8,
each T cell y gets a square {y, a, b, a + b − y} with a, b, a + b − y ∈ I (three holes).

*Counting.* There are ≤ 4 + max(2·27, 3·7) = 58 < 70 holes (the pair path and the |T| < 8
path are exclusive). Each existing hole excludes ≤ 26 values of
t, so |I| ≥ 26·70 + 430 suffices.

*Lemma H* (PROVEN (Lean): `PowerProducts/Holes.lean`, `holes_lemma`; construction in `holes_lemma.py`). Let the holes H in [lo + 3, hi − 3] be pairwise
≥ 7 apart, with |I \ H| ≡ 0 (mod 4) and #odd(I \ H) even. Then I \ H is a disjoint union of
squares. In it, all but ≤ 7 elements per hole lie in blocks {x, x+1, x+2, x+3}.
The hypotheses hold because everything outside I is already in squares (Step 2 invariants).

## 4. Assignment and signs (Z) (`clean_balance.assign_proof`, `balance_clean`)

Each gadget has a *type* (u, v) (its two directions). The basis
B = {e1 = (1,0,0,0), e2 = (0,1,0,0), d5 = (−2,0,1,0), d7 = (0,2,0,−1)} is unimodular. The
all-basis (AB) types are T0 = (e1, e2), (d5, e1) and (d7, e1). For each direction δ, C_δ is the
multiset of coefficients it receives. With free signs, the defect is
Σ_δ (Σ_{c ∈ C_δ} ±c)·δ.

**Rules.**
1. Sort the squares by (max(p, q), p + q). Blocks = the (1, 2) squares.
2. Parity: 2 blocks each to ≤ 4 types whose parity vectors u + v (mod 2) span F₂⁴.
3. 210 blocks each to the 3 AB types.
4. Squares with max > X = ⌊N/50⌋ go to T0 and (d5, e1) only, by D'Hondt on their remaining room.
5. Every other square is dealt by D'Hondt on the remaining capacities: the next square goes to
   the type maximising cap′/(dealt + 1).
6. Orientation:
   * blocks: the 1 goes to the direction with fewer 1s;
   * (d7, e1): d7 takes the larger coefficient;
   * T0: e2 takes the larger in 2 of every 3 squares of each max value;
   * (d5, e1) and types with no basis direction: alternate, per (type, max value);
   * a type with exactly one basis direction: the basis direction takes the larger.

**Lemma C (completeness)** — PROVEN (Lean): `PowerProducts/Complete.lean`, `complete_of_blocks`
(with P = 210) and `Complete.exists_signed_sum`. A multiset C is *complete* if, sorted, each c ≤ 1 + (sum of the
earlier ones). A complete C reaches every target t ≡ ΣC (mod 2) with |t| ≤ ΣC by signs. Suppose
1 ∈ C, C has ≥ 210 elements in {1, 2}, and Σ_{c ∈ C, c ≤ 210} c ≥ max C − 1. Then C is complete.
(In the construction: each basis direction gets ≥ PRE blocks, i.e. PRE coefficients in {1, 2}.
The take is min(PRE, cap/2 − filled), so the checker requires cap/2 ≥ PRE + 2. Each block
gives one 1 and one 2, to its two directions. The ≤ 4 later parity swaps of blocks keep the
{1, 2} counts and move ≤ 4 ones. Every basis direction b lies in an AB type (u, v) with ≥ PRE
blocks. The ones-balancing rule gives each block's 1 to the one of u, v with fewer 1s so far,
and counts only grow, so min(#1s of u, #1s of v) rises at least every 2 blocks of the type:
b ends with ≥ PRE/2 = 105 ≥ 5 ones, measured 319–539.)
*Proof.* Elements ≤ 2 come after a 1. An element c ≤ 210 has ≥ 209 before it. An element
c > 210 has every element ≤ 210 before it. ∎

**Lemma R (residual of the signed greedy)** — PROVEN (Lean): `signedGreedy_abs_le`. Process c₁ ≥ c₂ ≥ … descending from r = t ∈ {0, 1},
subtracting c when r > 0 and adding it otherwise. The final |r| is
≤ max(1, max_i (c_i − Σ_{l>i} c_l)).
*Proof.* Let D be that maximum. Induction on |r_j| ≤ D + Σ_{l>j} c_l, using |r_j| = ||r_{j−1}| − c_j|:
* if |r_{j−1}| ≥ c_j, the bound drops by exactly c_j;
* otherwise |r_j| ≤ c_j ≤ D + Σ_{l>j} c_l. ∎

So a direction δ whose coefficients are all ≤ X has
|r_δ| ≤ max(210, X − s210(δ)), where s210(δ) := Σ_{c ∈ C_δ, c ≤ 210} c.

**Lemma Z*** — PROVEN (Lean): `basis_absorbs` in `PowerProducts/Complete.lean` (basis decomposition
`basis_decomp`; parity and bounds as hypotheses). Suppose:
* the 4 basis directions are complete;
* the parity condition Σ_δ (ΣC_δ mod 2)·δ ≡ 0 (mod 2) holds (it can be arranged by swapping
  blocks, rule 2);
* the basis targets satisfy |t_b| ≤ ΣC_b.

Here the non-basis directions keep their greedy residuals r_δ, and the basis targets solve
Σ_b t_b b = −Σ_δ t_δ δ (unimodular). Then signs with total defect 0 exist.
Targets: |t_b| ≤ Σ_δ |coord_b(δ)|·(|r_δ| + 1) + 8.

**Lemma W (counting).**
* W := #squares with max = 210 ≥ #rough squares (210, Δ ≤ 210)
  ≥ (Σ_rows ⌊ℓ_r/2⌋ − 1.5(|S| + 18) − 24)/2 − A/211 − 1.
  *Row loss.* A row is an arithmetic progression x₁ < … < x_ℓ with step 210. Remove h pairwise
  non-adjacent cells and pair the rest consecutively. Within a run every pair has difference
  210, and a pair crossing a hole has 420. With X ≤ h crossing pairs and c ∈ {0, 1} a leftover
  top cell, #210-pairs = (ℓ − h − c)/2 − X ≥ ⌊ℓ/2⌋ − h − ⌈h/2⌉ − 1/2. Summed over the 48 rows
  with H = Σh ≤ |S| + 3 + 15 removed cells: loss ≤ 1.5H + 24.
  Consecutive grouping by lo leaves
  ≤ (A − A/6)/211 groups with lo gap > 210.
* D'Hondt: in any window of m consecutive dealt squares, a type receives
  ≥ cap′_τ(m − K)/Σcap′ − 1 of them (K = #types).
* For a type in which b takes the larger of every square (or 1/2, 2/3 of them), b gets 210 from
  that many of its window squares.

**Lemma N (few big squares).** Count a class square by its lower pair a (class s, gap g). Both
pairs of the square are consecutive in the sorted list of pairs with difference d = s·g. So its
other pair b satisfies b ≤ (the next g-pair of class s after a), and the span is
≤ s·(next-distance in the 210-periodic pairing pattern). Hence:
* #squares with max > X ≤ Σ_{classes s, gaps g} #{g-pairs with s·g > X or s·next > X};
* plus the last pair of each (class, gap) with A + 8 − a > X (its other pair ends below M ≤ A + 9);
* plus the perturbed classes (counted in both phases) and the O(|S|) partner, T, straddle and
  sparse rough squares (`z_check.nbig_bound`).

**Conditions checked** (`z_check.py` per n; `grid_check.py`; `tail_check.py`):
* (Zb) #blocks ≥ 638, where #blocks ≥ (|I| − 12 − 7·HOLES)/4 − 1 (the Lemma H interval starts
  at ≤ A + 13), and every AB type has cap/2 ≥ PRE + 2;
* the parity vectors u + v (mod 2) of the types span F₂⁴. This is checked per n and per
  interval; the type set only grows with A;
* (Zr) the big-square bound ≤ the room of T0 and (d5, e1);
* (Z1) s210(b) ≥ N for b ∈ {e1, e2, d5} and s210(d7) ≥ X. With Lemma C (all coefficients are
  < N; d7 only gets ≤ X) the basis is complete;
* (Z3) Σ_δ |coord_b(δ)|·(ρ_δ + 1) + 8 ≤ s210(b), where ρ_δ = 210 if s210(δ) ≥ X − 210 and X
  otherwise (Lemma R).

## 5. Ranges

* n ≤ 1000: Lean certificates.
* 1000 < n ≤ 77169: every n by direct exact computation (greedy sweep to 6000, class sweep
  beyond).
* n ≥ 77170 = max(Z threshold 70030, E1 threshold 77170): the inequalities of §3 and §4,
  checked as follows (at 77170 the (Z) margin is ≥ 1.035 even with the big-square bound
  raised by 90; just above 70030 it is only 1.00003, so (Z) is not relied on below 77170):
  * exactly for every n from 77170 up to 1.2·10⁶;
  * on 4477 A-intervals covering A ∈ [1.5·10⁶, 10¹²], i.e. n up to about 4.8·10¹¹;
  * analytically for A ≥ 10¹²: relative error terms are explicit and decreasing; evaluated at
    10¹² with margins (Z) 1.60–1.82 and (E1) 0.031A.

## 6. To do before calling this a proof

Done: the audits of the checkers (`AUDIT_checkers.md`) and of the period tables, the D'Hondt
window lemma and Lemma P (Pd) (`AUDIT_tables.md`), with every fix applied and the scans rerun;
the E1 scan to 1.2·10⁶.

Remaining:
* Fold in the end-to-end review `research/scratch/AUDIT_proof.md` (no BUG; 4 GAPs: Lemma S
  crossing-pair gap 13, the proof of M ≤ A + 9, a "Lemma 0" for the cores, the analytic tail
  written out). Class sweep done (6000..77169, all OK); E1 scan done; Z scan passed 1.1·10⁶.
* **Mandatory** (owner, 2026-12-05): a full Lean proof; see `research/plan_full_lean.md`.
