# Agent A — local tile rearrangements: SUMMARY (round 1, 2026-12-19)

Branch `exp/beauty-a`, directory `research/beautiful/a/`. Proofs: `PROOF.md`. Log: `LOG.md`.
Scripts (untrusted aids): `heights.py` (height law), `sim.py`/`chain.py`/`sweep.py` (exploratory
greedy), `scheme.py` (exact implementation of Theorem A with invariant checks).

## Strongest results

1. **Height law — PAPER (PROOF §1), TESTED all even N ≤ 65536 (`heights.py`).** Counting every
   odd k ≤ N as a column: H(2N) = 2H(N) + Σ_{set bits j} (e_j − 2e_{j+1} + e_{j+2}) and
   H(N+2) = H(N) + e_1 + e_{v+1} − e_v (v = v2(N+2)); so H(2N+2) = H(2N) + e_2 and **the odd
   transition changes no base column** (agrees with Agent F). One rule per set bit — "two columns
   of height j+1 → j and j+2" — covers the exponent/base boundary (bits 0–2), the body (bits
   3..t−1) and column 1 (bit t). The top bits b_{t−1}, b_{t−2} never change along a chain.

2. **Theorem A (tile propagation) — PAPER (PROOF §3), TESTED (`scheme.py`).** In the tile model
   (atoms 3, 4, 5, movable intact), assume the interfaces (S) atoms double, (F) column 1 delivers
   one rainbow column of height t per generation, (Bd) the boundary bits 1, 2 are supplied by the
   arithmetic. Then the invariant
   * (B) bank: ≥3 columns 8:{3,5}, ≥2 8:{4,4}, ≥3 9:{4,5}, ≥1 9:{3,3,3};
   * (M) every height 10 ≤ h ≤ t−2 has ≥ 2 *good* columns (two atoms of consecutive sizes);
   * (T) the top columns (heights t−1, t) are good, all robust except the last B-swapped one;
   propagates through N → 2N and N → 2N+2, for t ≥ 15, using per generation only:
   copy swaps (two copies of a good column exchange a and a+1), the **feed** (the fresh column from
   column 1 takes the climbing role by one unit exchange with a copy of the old tallest column),
   and **at most five switch flips** (8: {3,5}↔{4,4}, 9: {4,5}↔{3,3,3}), independently of N.
   TESTED: random chains (each step 2N or 2N+2 with prob 1/2), 50–60 generations (N up to 2^75),
   from canonical starts at N0 = m·2^k, m ∈ {4,5,6,7} (all four top-bit patterns), k = 15..23,
   3 seeds: all OK; N0 ∈ [16384, 17384] step 8: 126/126 OK; 2000 random N0 ∈ [2^14, 2^30),
   60 generations, with the exact (T) robustness check: 2000/2000 OK; with (F) forced rainbow,
   1500 random N0 ∈ [2^15, 2^18), 50 generations: all OK.
   The bank needs a constant number of columns because doubling replenishes it (2c − out ≥ c).

3. **Lemma 3 — PAPER.** The rigid heights 4, 5, 6 need the inventory changes u, w − u, −w
   (u = {3,5}↔{4,4}, w = {3,3,3}↔{4,5}); these sum to zero: a binary digit climbing through
   heights 4, 5, 6 borrows odd atoms and gives them back. u, w generate all size-preserving
   inventory changes (Lemma 2).

4. **NEG (PROOF §4).** N-A1: pair-local moves cannot sustain the tallest column when
   b_{t−1} = 1 (atom count fixed, height grows by 1 per generation); minimal observed failure
   N0 = 1536 (column {5,5,5} at height 15 after 5 generations). N-A2: atoms made from column-1
   sibling pairs are even (4, 6), so the numbers of 3- and 5-atoms exactly double; column 1 must
   carry odd "pilot" atoms when t is odd. N-A3: no canonical (history-free) packing c(h) exists;
   the state must be carried (bank + top lineage).

5. Alphabet: {3,4,5} is forced; 6-atoms help only column 1's parity.

## Answers to MISSION §6
1. Yes: one universal move (copy swap a ↔ a+1) plus switch flips; ≤ 5 flips per generation.
2. Yes: short columns (4, 5, 6) are handled by a constant bank of 8- and 9-columns.
3. Yes, as an invariant closed under both transitions (Theorem A), given (F) and (Bd).
4. Yes: column 1 produces the fresh column F, which also feeds the climbing tallest column.
5. Yes: atoms move intact (translation invariance); copy swaps never alter an atom.
6. {3,4,5} is minimal and forced.

## What Theorem A assumes from others (interfaces)
(S) S2 split of atoms (LEAN). (F) column 1 → a rainbow column of height t each generation: needs
x ≡ −t (mod 4) three-atoms (pilot atoms kept in column 1, N-A2) + 4-atoms from sibling pairs (H2)
+ one 8-flip; rainbow once t ≥ 21. Column-1 bookkeeping (how many pilots, singles left for the
2-adic balance) is for Agents C/D. (Bd) bits 1, 2 (exponent/base boundary, N ≢ 0 mod 8 and the
odd transition's extra exponents) are arithmetic (Agent D, H5). (Base) a packing of some N0
satisfying Inv(N0) — canonical packings do for N0 ≥ 2^14 (`scheme.initial`, TESTED).

## Scorecard (honest)
Theorem A as the packing layer of a doubling proof: conceptual simplicity good (one swap rule,
two switches, one feed), motivation natural, uniform in N, very visual (columns of blocks,
"swap one block between twin columns"), exceptional cases: rigid heights 4–9 table + top lineage
(moderate), independence from computation: complete hand proof, generality modest. Tier B as a
component; the overall proof's tier depends on (F), (Bd) and the 2-adic balance.

## Open / next
* Prove (F) from the arithmetic of column 1 (pilot atoms + sibling 4-atoms) jointly with C/D.
* Lower the threshold t ≥ 15 / 21; check whether (M) can be weakened to one good column.
* Visual: an animation of one generation (twin columns, one swap per binary digit).
