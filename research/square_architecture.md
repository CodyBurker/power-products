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
  (`data/tilings/hybrid_S1000.json`, `research/scratch/hybrid_tiling.py`); C = 2.2931 exactly.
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
