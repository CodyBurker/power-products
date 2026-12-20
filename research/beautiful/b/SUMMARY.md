# Agent B — SUMMARY (global tile inventory). Rounds 1–2, 2026-12-19/20.

## Round 2 headline (EXACT.md) — closes H's discard gap
* **Theorem E (PAPER; TESTED vs DP, 0 differences).** Exact packing (nothing discarded) ⇔ clock
  settings zᵢ ≡ Lᵢ (mod 4), −Lᵢ/3 ≤ zᵢ ≤ Lᵢ/5, with Σz = q − p, Σ|z| ≤ p + q and
  #{i : Lᵢ ≢ 5zᵢ (mod 8)} ≤ r (#fours). Spare odd tiles go in as 3+5 pairs replacing 4+4. Self-
  contained five-line proof; the cited lattice-polygon theorem is no longer needed.
* **Corollary W (explicit window, TESTED).** Around the canonical packing: |Δ(q−p)| ≤ 4u,
  A* + 4u ≤ p + q ≤ A* + flex − 2u (u ≤ switch pool); flex ≈ N/207, pools ≈ N/1100.
* **Theorem R (PAPER, crude constants; TESTED).** Charge copy (children inherit the clock
  setting; a digit split z, z → z−1, z+1) + ≤ 3ℓ + 4 + K/2 switches per generation; the four
  margins (spare pairs, spare fours, ±switch pools) obey x' ≥ 2x − O(ℓ + K): a margin of order
  log N is self-renewing, exact packings at every generation, both transitions, all classes.
  With D's K = 12 the tested threshold is N₀ ≈ 2^14 (worst-case constant δ).
* Interface for class n ≡ 1: virtual cell on column 1 inside the recursion; at the terminal
  n ≡ 1, column p shortened by 3 (gadget tile) — O(1), Theorem E applies directly.
* PROOF.md §5 items 2–3 (dissolution, free 4-tiles) are superseded.

## Round 1 (below; Theorem 2 = the "with discard" staircase, still correct, now a corollary)

Full statements and proofs: `PROOF.md`. Log: `LOG.md`. Scripts: `columns.py`, `polygons.py`,
`region.py`, `frontier.py`, `sweep_frontier.py`, `margin.py`, `reserve.py`, `chains.py`, `dynamics.py`.

## Best statements

1. **Charge lemma (PAPER, one line).** Charge of a tile = size − 4 (3 → −1, 4 → 0, 5 → +1).
   A column of height L takes a given set of 3s and 5s (completed by 4s) iff they fit and their
   net charge ≡ L (mod 4). Each column is a 4-hour clock; a 3 turns it back, a 5 forward.

2. **Packing theorem (PAPER; TESTED vs exact DP for every even N ≤ 8000 and 123 sampled N ≤ 20000).** With
   n_r = #columns of height ≡ r (mod 4), f₃ = #{L ∈ {3,7,11}} + 2#{L = 6}, f₅ = #{L = 5},
   n₆ = #{L = 6}: the columns can be filled with fours, ≤ p threes and ≤ q fives (unused odd tiles
   of total charge ≡ 0 mod 4, to be dissolved into 4s) iff q − p ≡ ΣL (mod 4) and
   p ≥ f₃, q ≥ f₅, p + q ≥ n₁ + 2n₂ + n₃, 3p + q ≥ n₁ + 2n₂ + 3n₃ + 4n₆, p + 3q ≥ 3n₁ + 2n₂ + n₃.
   Proof (half a page): necessity = Lemma 1 mod 4; sufficiency = a convex staircase of option
   switches 555→3, 55→33, 5→333 taken cheapest first, whose three pieces lie on the three lines.
   Without discarding: exactly the lattice points of the Minkowski sum of the column polygons
   (TESTED same range; the 2-D lattice Minkowski property — cited, not reproved). Edge directions
   = 7 elementary exchanges (35↔44, 333↔45, 334↔55, 3333↔444, 5555↔44444, 3444↔555, 33333↔555).

3. **Doubling law (PAPER from H1; TESTED every even N ≤ 3000).** The five right-hand sides
   G_u satisfy G_u(2N) − 2G_u(N) = Σ_{set bits j < top} Δ²g_u(j+1) + g_u(top), with g_u 4-periodic
   in L (exceptions L ≤ 11). Second differences of a 4-periodic function: the digit corrections
   cancel over every 4 doublings; |e_u| ≤ 4·popcount + 3 (N ≥ 128). M(2N + 2) = M(2N): the odd
   transition is geometrically identical.

4. **Reserve theorem (PAPER).** Reserve μ_u = u·v − G_u. If supply goes v → 2v + δ with bounded
   δ (cost K), then μ' ≥ 2μ − e − K, so a reserve ≥ 4·(#binary digits) + 4K + 7 is preserved
   forever under both transitions (relative errors summable). TESTED: with the max-reserve start,
   all 2^9 digit sequences survive for every even N₀ ∈ [988, 2048] (K = 0).

5. **NEG (assumptions: supply exactly doubles, odd tiles are never created, alphabet {3,4,5}).**
   Zero reserve is fatal: an inventory on the frontier of direction u cannot be continued through
   any N with e_u(N) > 0 (e.g. from N₀ = 512 the chain dies at 4096; all N₀ ≤ 986 fail some
   9-step chain). So a reserve is necessary, and the base design must carry it. The feasible sets
   are tiny for small N (|F| = 1 for N ≤ 256, 2 at 512, 22 at 2048): flexibility is ≈ N/256 tall
   columns, the maximal reserve ≈ N/260.

## The interface (geometry ⟂ arithmetic)
The packing layer needs only: (i) odd tiles double up to bounded δ (S1/S2, type conservation);
(ii) surplus odd tiles of even total size can be dissolved into 4-tiles (H2; PAPER: a union of
whole zero-sum tiles of even total size has an even number of each type d); (iii) 4-tiles free;
(iv) a base design with reserve. No local exchanges, no column memory. The 2-adic balance is
separate (Agent C); dissolution changes D, which Agent C must absorb.

## Scorecard of the packing layer (as part of a doubling proof)
Conceptual simplicity high (clock mod 4 + staircase); motivation natural; uniform; very visual
(clock, staircase in the (3s,5s)-plane); exceptions: the 5 short heights {3,5,6,7,11};
independent of computation (pure paper) except the threshold where reserve ≥ need (≈ N₀ ~ 10³).

## Open / next
* Can the arithmetic CREATE odd tiles? Children of ONE quad: never as 3+5 in 3000 random tests
  (a zero-sum triple of children needs an almost-zero-sum parent triple, |±x±y±z| ≤ 3). Untested:
  children of several tiles jointly, or boundary elements. If some mechanism exists, the
  reserve requirement disappears. Otherwise: which base designs carry the reserve (CP-SAT with
  objective "max 3+5 in tall columns")?
* Generalize to alphabets with 6-, 7-tiles (charges mod 4 still work; more options per column).
* Sharpen Theorem 3 using the 4-cycle cancellation (needed reserve ~ 2·#bits ≡ 3 mod 4).
