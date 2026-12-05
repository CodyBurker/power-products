# Square architecture: single-column gadgets + one global ℤ⁴ balance (2026-12-05)

Status: the gadget identity is PROVEN in Lean (`PowerProducts/Square.lean`); the construction is a
research prototype (`research/scratch/square_construct.py`) that is COMPUTATIONALLY VERIFIED on
every n tried (100..1900 step 100, 2000..2015, 5000; seconds each). Nothing below about *all* n is
proven. This file is meant as the blueprint for a uniform proof.

## Why this replaces cubes

A cube = two square gadgets whose defects cancel. Requiring cancellation *pairwise* is what made
the cube construction rigid: base tiles had to be paired across columns or by shape, and exponent
APs had to be paired by difference. Square gadgets only need **one global condition**.

**Gadget.** A base tile in one 7-rough column k: `a = s·k, b = su·k, c = sv·k, d = suv·k`
(a·d = b·c; s, su, sv, suv 7-smooth, u, v rational), with exponents `e, e+p, e+q, e+p+q`; a, d go
left, b, c right.

**Identity (PROVEN, `square_defect`).** `prodPow L · b^p c^q = prodPow R · d^(p+q)`,
i.e. `L / R = v^p · u^q`. In valuations: the gadget's imbalance is the vector
`w = p·vec(v) + q·vec(u) ∈ ℤ⁴` (coordinates 2, 3, 5, 7). The column k (all its big primes) and
the offset e drop out. Relabelling the square (8 symmetries) and swapping sides gives 16
orientations: w ∈ {±p·vec(v) ± q·vec(u), ±p·vec(u) ± q·vec(v)}.

**Global balance (PROVEN, `prodPow_flatMap_defect`, `balanced_of_defect`).** A family of gadgets
plus plain pairs is balanced iff the total imbalance vector is 0 in ℤ⁴. Plain pairs (z, e) with z
7-smooth contribute ±e·vec(z); base 1 contributes nothing (1^e = 1).

## The construction (prototype)

1. **Bases.** Greedy tiling 𝒯 of the 7-smooth numbers (`greedy_tiling.py`); cell s·k (k 7-rough)
   is a base iff `max(tile(s))·k ≤ A`. Every (tile, column) is one gadget: **no column pairing, no
   shape pairing, no loss from odd columns.** A is the smallest bound with ≥ G = (n − z)/4 gadgets;
   extra gadgets (largest cells) are dropped. Reserve Z = the z smallest 7-smooth numbers
   (z ≡ n mod 4, z ≈ 24); tiles meeting Z in column 1 are not used there.
2. **Exponents.** E = the rest (|E| = n). Pair E **in sorted order**: (e₁,e₂), (e₃,e₄), … .
   Two disjoint pairs with the same difference q form the additive square x + {0, y−x} + {0, q}.
   Group the pairs of each difference two by two; for a difference with an odd count, one pair goes
   to the reserve part X; fill X up to size z with whole squares.
3. **Balance.** Match gadgets to squares in order. Greedy orientation (minimise ‖running sum‖)
   for all but the last F = 48 gadgets; then one CP-SAT model chooses the orientations of the
   last F gadgets and the signed bijection Z ↔ X so that the total vector is exactly 0.

Measured: greedy residuals are small (|S| typically < 30 per coordinate up to n = 2000, a few
hundred at n = 5000); the final model is solved in < 15 s. A 3-smooth reserve fails sometimes
(n = 2002: proven infeasible at once — the 5- and 7-coordinates then have a parity obstruction);
a 7-smooth reserve fixes it.

## Why the exponent side is now explicit

Under the tiling rule E = {x ≤ N : x > A·s(x)/max(tile(s(x)))} (s(x) = 7-smooth part), apart from
the reserve. The only tile with ratio > 4 is {1, 2, 3, 6} (tile of 1), so:
* E ∩ [1, A/6] = ∅ (no tile has ratio > 6);
* **every 7-rough number in (A/6, N] is in E** (class s = 1, tile {1,2,3,6});
* hence consecutive elements of E above A/6 differ by at most the Jacobsthal number of 210,
  which is 10. The sorted pairing uses at most 10 difference values.

So step 2 is a fully explicit rule; the only bookkeeping is one parity bit per difference
(≤ 10 bits), absorbed by the reserve.

## Proof blueprint for all n (lemmas still to prove)

* **(B) Base capacity.** For an explicit tiling 𝒯 of the 7-smooth numbers into multiplicative
  parallelograms, and all N ≥ N₀: the number of gadgets with max cell ≤ A is ≥ (N/2 − z)/4 for
  some A ≤ N. Needs: an explicit, provable 𝒯 (the greedy is not provable as is) with
  Σ_s s/(max tile(s))/s large enough; computed constant for the greedy: capacity 0.532 N.
  **Progress:** a provable tiling exists with capacity 0.524: background T0 = {s,2s,3s,6s}
  (s = 4^a 9^b 5^c 7^d) plus a finite exact patch of 49 tiles below S0 = 1000
  (`data/tilings/hybrid_S1000.json`, `research/scratch/hybrid_tiling.py`); C = 19660913399/8573040000 ≈ 2.29334 exactly (audit/capacity; earlier "2.2931" was mis-rounded).
  The construction runs end to end with it (n = 1000..9000).
* **(E) Exponent pairing.** Elementary given (B)'s threshold structure and the Jacobsthal bound
  j(210) = 10 (a finite check). Needs care only at the reserve and at the dropped gadgets.
* **(Z) Balance lemma.** Given G gadget vectors with their 16 orientations and the reserve
  Z ↔ X, there is a choice with total 0. This is the new core. Ideas for a proof:
  - the greedy keeps the running sum in a bounded box if, at every step, the 16 options contain
    vectors pointing "against" the current sum (needs vec(u), vec(v) of the tiles to span ℤ⁴ often
    enough, and p, q bounded — q ≤ 10, p = distance between two same-difference pairs);
  - exact zero from a bounded residual: a fixed finite set of "correction" gadgets plus the
    reserve; a finite (decidable) check for every residual in the box.
  The parity obstruction seen with a 3-smooth reserve shows that the reserve must reach every
  class of ℤ⁴/2ℤ⁴.
* **Small n.** Certificates (`solution_of_le_1000`, extending).

Open questions recorded in OPEN_QUESTIONS.md: (i) an explicit tiling with provable capacity > 1/2;
(ii) a proof of the balance lemma (Z), possibly with p bounded by grouping only nearby pairs.

## Solver-free construction (2026-12-05, `research/scratch/explicit_construct.py`)

Every step is an explicit rule; no solver is called for a given n.

1. **Bases.** Hybrid tiling (T0 background + the 49-tile patch below 1000). Gadget = (tile,
   column k), k 7-rough; take the G gadgets with the smallest max cell (A = that max), minus the
   first column-1 tiles, which belong to the core. If #odd(E) would be odd, the last gadget is
   swapped for one whose tile has the other parity (every additive square has 0, 2 or 4 odd
   elements, so #odd(E) even is necessary).
2. **Core.** A fixed balanced set (first t column-1 tiles + j top exponents N−d), balanced
   identically in N, one per n mod 4 (`data/tilings/cores.json`, `core_search.py`).
3. **Exponents: greedy local squares.** Repeatedly take the smallest remaining a ∈ E and the
   square {a < b < c < d}, a + d = b + c, among remaining elements with the smallest d (search the
   next K = 60, then 400, then 3000 remaining elements). Square (x, p, q) = (a, b−a, c−a).
4. **Assignment.** Squares of span p + q > 40 go to the gadgets whose two directions are the
   most popular; the rest in a fixed pseudo-random order.
5. **Balance** (see the lemma below): swaps so that every direction owns coefficients 1 (basis
   directions ≥ 8), an F2 swap fix of the parity vector, small directions aimed at S mod 2,
   weighted least-squares targets for the large ones, exact targets for the unimodular basis
   e1 = (1,0,0,0), e2 = (0,1,0,0), d5 = (−2,0,1,0), d7 = (0,2,0,−1), each reached by the signed
   descending greedy.

**Evidence (COMPUTATIONALLY VERIFIED, exact big-integer check of every output):** sweep of every
n in 1000..6000 and n = 6001..100000 step 97 in progress (`data/explicit/sweep_greedy.log`, one
line per n; no failure so far), plus n = 10⁵, 2·10⁵;
n = 2·10⁵ takes 11 s. Below n ≈ 1000 the rule fails (base capacity, small directions) — that range
is covered by the certificates (`solution_of_le_1000`).

**Span data.** Max span of a greedy square: 220 (n = 5000), 1088 (2·10⁴), 956 (5·10⁴),
832 (10⁵), 1120 (2·10⁵) — not growing. The long squares all lie in (A/6, A/3) and contain two
even elements. Reason (proof sketch): an additive square has an even number of even elements;
in (A/6, A/3] the only even exponents are the T0-tail classes s > S0 (min of a ratio-6 tile), so
consecutive even exponents there are far apart. They are never more than 4096 apart: every
x = 1024·j with j ≡ ±1 mod 6 has s(x) = 1024·5^c 7^d > 1000 and (v2, v3) = (10, 0) even, hence is
the min of its T0 tile and an exponent above A/6. Forcing a dense even class there (tile
{4, 8, 12, 24}) costs too much capacity (C → 2.028, base fraction 0.464 < 1/2): see
`research/failed_approaches.md`.

### Lemmas for all n — status

* **(Z) Balance lemma — PROVEN on paper (elementary), conditional on its hypotheses.**
  *Complete multisets.* Call c₁ ≤ … ≤ c_m (positive integers, sum S) complete if
  c_i ≤ 1 + Σ_{j<i} c_j for all i. Then every t ≡ S (mod 2) with |t| ≤ S is a signed sum Σ ε_i c_i,
  and the descending greedy (give c the sign that moves the residual r toward 0; start r = t)
  finds it. Proof: invariant |r| ≤ c + S_rest and r ≡ c + S_rest (mod 2) before processing c
  (S_rest = sum of the smaller ones); if |r| ≥ c then |r − sign(r)c| ≤ S_rest; if |r| < c then
  |r − sign(r)c| ≤ c − 1 ≤ S_rest by completeness (r = 0 forces c ≤ S_rest by parity).
  *Lemma.* Directions Δ ⊂ ℤ⁴, a unimodular basis B ⊂ Δ. Fix the swaps; let C_δ be the multiset of
  coefficients on δ, S_δ its sum. Suppose (i) every basis direction is complete, (ii)
  Σ_δ (S_δ mod 2)·δ ∈ 2ℤ⁴, (iii) S_b ≥ Σ_{δ∉B} m_δ·|coord_b(δ)| for b ∈ B, where m_δ = 1 if C_δ is
  complete and m_δ = max C_δ otherwise. Then signs with total 0 exist. Proof: non-basis δ get
  t_δ = S_δ mod 2 if complete, otherwise the greedy value (|t_δ| ≤ max C_δ, t_δ ≡ S_δ mod 2); the
  basis targets t_b = −coord_b(Σ_{δ∉B} t_δ δ) have the parity of S_b by (ii) and |t_b| ≤ S_b by
  (iii); apply completeness on each b.
  The prototype's least-squares step is only a heuristic for keeping targets small; the lemma
  needs only (i)–(iii). (i) and (iii) hold as soon as each basis direction gets enough squares
  with a coefficient 1 or 2 (the top interval of E is a run of consecutive integers and gives
  squares {x, x+1, x+2, x+3}, (p, q) = (1, 2), in any number), and every square has span ≤ P₀
  with a rare direction never receiving a large coefficient (rule 4). (ii) is the F2 swap fix:
  a swap of a gadget with p − q odd adds dv + du mod 2; it needs those vectors to span F2⁴ (true
  for the tiles {1,2,3,6}, {4,5,8,10}, {7,9,14,18}, … in many columns — a finite check).
* **(E″) Square partition lemma — OPEN, now reduced to counting** (see "Class scheme" below; the
  rest of this bullet is the older route).
  **(E″, old route)** For n ≥ n₀, E can be partitioned into
  additive squares of span ≤ P₀ (P₀ absolute). Evidence: the greedy never failed in the sweep.
  Route to a proof: (E1) even exponents have gaps ≤ 4096 (above); (E2) pair consecutive evens
  (e, e + D) and give each an odd 7-rough partner pair (o, o + D) with o − e < 210 (CRT); (E3) the
  remaining odd elements — all 7-rough numbers in (A/6, N] minus the partners, plus sparse odd
  non-rough classes — partition into squares. (E3) is the open core: the rough numbers alone
  partition period by period (the consecutive pairing of the 48 residues mod 210 uses
  differences 10, 4, 4, 2, 4, 4, 6, 6, 2, 4, 8, 2, 2, 8, 4, 2, 6, 6, 4, 4, 2, 4, 4, 10 — every
  difference an even number of times), but the holes and the sparse extra elements need a local
  repair argument (finite check per local pattern, or an absorber).
  Alternative tried on paper: partition each class s·(rough interval) by the period pattern and
  absorb the leftovers in the top interval. Provable, but leftovers are too many for moderate n
  (Σ_s min(|E_s|, 120) ≈ 0.8 of the top interval at n = 10⁵, 2.4× at n = 10⁴).
* **(B) Capacity** — explicit counting with the hybrid tiling (C ≈ 2.29334), done: see `research/proof_outline.md`.
* **Range.** A proof valid for n ≥ n₀ must be joined to verified computation for n < n₀. Running the
  full construction costs ≈ n/2·10⁴ s per n, so n₀ must be ≲ 3·10⁴ for a direct sweep — or only the
  lemma hypotheses (partition success, completeness, parity) are checked per n, by fast code.

## Class scheme: a provable route to (E″) (2026-12-05, `research/scratch/class_scheme.py`)

Supersedes the row scheme (`row_scheme.py`) as the proof template: no run-parity bookkeeping,
no search, every step is an explicit rule. `PAIRING = 'class'` in `explicit_construct.py`.

**Structure used.** Below the top interval I = [M, N'] (everything above the largest base is an
exponent), E splits into *classes* by 7-smooth part s: E_s = s·K_s with
K_s = {k 7-rough : A/max(tile(s)) < k ≤ A/s} (an interval of 7-rough numbers; finitely many core /
parity-swap modifications). Class s = 1 is the rough class R (every 7-rough number in (A/6, M)).

**Steps.**
1. Each class s ≥ 2: consecutive pairing in sorted order; an odd class leaves one singleton (any
   even index may be chosen — positions are spread to keep singletons sparse). All class pairs
   are grouped **globally by difference** (two pairs of equal difference = a square); at most one
   pair per difference is left and is split into two singletons.
2. If #even singletons is odd, the bottom of I (M, or M and M+1) joins the singletons
   (#even(E) is even, so the parity defect sits in I).
3. Odd singleton y: absorber square {y, a, b, c} of unused rough numbers (any of the three shapes
   y + c = a + b, y + a = b + c, y + b = a + c). Even singletons: paired consecutively (never at
   distance 210), each pair (e, e+D) gets a rough partner pair (o, o+D). Cells are chosen
   **isolated** (both row neighbours o ± 210 still unused, or o at a row end).
4. Rough rows (mod 210) minus the used cells: consecutive pairing per row. Because holes are
   isolated, the differences are 210 and 420 only; group globally by difference. Leftovers: ≤ 2
   pairs and the top cell of each odd row (≤ 48) → the set T.
5. T is absorbed by I: T elements paired T[i] ↔ T[i + |T|/2] (differences ≥ 7), each pair
   (y, y+D) gets a partner pair (t, t+D) in I, holes pairwise ≥ 7 apart; I minus the holes is cut
   by **Lemma H**.

**Lemma H (interval with sparse holes) — PROVEN (elementary), construction implemented and
checked on 20000 random instances (`research/scratch/holes_lemma.py`).** If holes H ⊂ [lo+3, hi−3]
are pairwise ≥ 7 apart, |[lo,hi] \ H| ≡ 0 (mod 4) and #odd([lo,hi] \ H) is even, then [lo,hi] \ H is a
union of additive squares. Walk left to right with the carry c = (unused elements below the hole)
mod 4: c = 0 nothing; c = 2 square {h−2, h−1, h+1, h+2}; c = 1 straddle pair (h−1, h+1);
c = 3 square {h−3, h−2, h+2, h+3} + straddle pair (h−1, h+1); the rest are blocks of 4
consecutive integers. Straddle pairs all have difference 2, so they pair up into squares; their
number s is even because every block / local square has exactly 2 odd elements and a straddle
pair has 2 or 0, giving #odd = (|I\H| − 2s)/2 + 2e, i.e. s ≡ |I\H|/2 − #odd ≡ 0 (mod 2).
(Single holes cannot be handled locally when c is odd — #odd of the gadget is then odd — which is
why the straddle pairs are needed; an even-distance pair of holes alone in an interval of length
≡ 2 mod 4 is impossible by the #odd invariant, so T must be absorbed as a whole.)

**Evidence (COMPUTATIONALLY VERIFIED, exact check of the final product identity):** n = 6000,
6126, 7000, 10⁴, 2·10⁴, 5·10⁴ and the sweeps `data/explicit/sweep_class_{a,b,c}.log`
(6000..12000 step 7, 12001..10⁵ step 997, 1000..6000). Below n ≈ 6000 it fails because |I| is too
small for T (|I| ≈ 0.045 N); that range is covered by the greedy sweep and the certificates.

**What remains to prove (all quantitative, no structural gap):**
* (A) *absorber existence by counting.* For y odd and X = 210 m, the ordered pairs (a, b) in
  (y, y + X]² with a, b, a + b − y 7-rough number m²·N(y mod 210), with
  N(ρ) = ∏_{p∈{3,5,7}} N_p(ρ), N_p = (p−1)(p−2) if p | ρ else (p−1)² − (p−2); N ≥ 2·12·30 = 720.
  Each bad cell (used, or row neighbour of a used cell) kills ≲ 3·(48/210)·X pairs, so an isolated
  absorber exists in the window once m > ≈ 0.2·(#bad cells in [y, y + 2X]). Even partners:
  #{rough r : r + D rough} ≥ 1·1·3·5 = 15 per period. Needs a bound on the **local density of
  singletons** (positions are ours to choose in step 1; total #singletons ≤ #classes + 2·#distinct
  class differences = O(log⁴ N), measured 260–600 for n ≤ 5·10⁴).
* (T) |I| ≥ max D + 7·(#holes) + 6 with #holes ≤ 2·(48 + 2 + 1): true once N ≳ 2·10⁴ (|I| ≈ 0.045 N);
  measured: works from n ≈ 6000.
* (B) capacity and (Z) balance hypotheses, as before. Note the balance step coped with
  max span up to 5.6·10⁴ (n = 5·10⁴): large spans are harmless when they go to popular
  directions (completeness only needs each coefficient ≤ 1 + the sum of the smaller ones).
