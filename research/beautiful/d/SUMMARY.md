# Agent D / D2 — SUMMARY (recursive tiling, layer (T)), updated 2026-12-20 by D2

Branch `exp/beauty-d`, directory `research/beautiful/d/`. Main files: `RULES_T.md` (the recursion,
§6 round-2 updates, §7 Q(n) and base window), `END_LEMMA.md`, `TERMINAL.md`.

## Results (labels as in RULES.md)
1. **Run Lemma** (PAPER; `runlemma.py`): Φ maps a run of m tiles with a linear identity to a run of
   2m tiles with the same identity, starts 2x − δ/2; "identity holds for all i" ⇔ "children form a
   run". Interval designs are carried by Φ with exact interior boundaries; only the four ends move.
   Caveat (TESTED): run *lengths* tied to column counts do not commute with Φ (m(2N) − 2m(N) grows
   like log N), so G's design and the recursion share the shape, not the parameters.
2. **End Lemma** (END_LEMMA §3): in each class N mod 8 the chain extremes are affine in N
   (Clo = 2·Olo exactly). Necessity of two parity conditions (#tiled Olo even, #tiled odd even):
   PAPER. Sufficiency, all residue vectors, lifts ≤ r + 4: TESTED and PAPER per class (742 explicit
   linear identities) in classes 0, 1, 3; class 2 has 26 extra vectors without a tiling at these
   lifts (OPEN, none used by the recursion). The parity lemma *is* D's NEG obstruction: the four rows
   out of n ≡ 1 are exactly the end-parity-excluded vectors, hence the eighth sites.
3. **Recursion rows** (PAPER): 16 rows, dependence only on N' mod 8 (mod 16 with a site), each a few
   linear identities, valid for every N' > 148 (`rows.py`, `rows_small.py`). Every tile is a domino
   quad, a chord s_{c−i} + s_{c+i} = v_c, or an α-relation (N/4 + N/4 = N/2; N/2 + N/2 + N = N + N;
   N/4 + 5N/8 + 5N/8 = N/2 + N; 1 + N = N + 1) whose small defect is paid by a domino.
4. **Counts for B** (PAPER from the rows): γ(T) = (n3, n5) depends only on the transition
   (table in RULES_T §6); the bulk inventory doubles exactly; δ = γ(T_new) − 2γ(T_old); K_p = 2,
   K_q = 4.
5. **Terminal square for n ≡ 1** (TERMINAL.md; PAPER per case, 64/64 cases): with run-quad runways
   around p² and p² + 1 (p² ∈ (N/2, N)), the last step 0 → 1 or 2 → 1 ends in a genuine solution:
   p² carries e near p² (or e = N/4 + 1, whose double is the first element of C), the column-p piece
   is a chord around e, (e − d) + (e + d) = 2e — the same identity as v_c = 2s_c. ≤ 1 odd tile.
6. **Class 2 variants**: n ≡ 2 (mod 8): 1 in a tile (unit five); n ≡ 6 (mod 8): 1 loose on a
   column-1 cell (forced by parity, F's A2).
7. Earlier (D): frontier theorem, end table (≤ 1 element per end per step).

## Obstructions
- End parity (PAPER): #Olo and #odd elements in tiles are even ⇒ no end-only repair out of n ≡ 1.
- Generic cluster (PAPER): around a square p² every tile has signed count 0 unless it reaches a second
  generic point or pays an odd-even domino by an end defect (TERMINAL §2).
- Lengths vs Φ (TESTED): exact-inventory interval designs cannot be propagated by bounded steps;
  the recursion needs B's exact packing with drift (Theorem E/R).

## Open
- A one-page hand proof of the End Lemma (currently a finite list of identities per class); a
  uniform statement for the 64 terminal cases; class 2's 26 vectors.
- Base window: tiling layer needs n₀ ≥ 37; B's Theorem R with K_p = 2, K_q = 4 sets the real n₀;
  base states for every n in [n₀, 2n₀+1] with reserves at the ends, at 5N/8 / 7N/8 (class 1) and at
  the target's α_p (class-1 targets). With G's design as the base, n₀ = 3176 and the recursion is
  then not needed for existence.

## Scorecard of the recursive architecture (MISSION §3), honest
- Simplicity: one move (double, re-cut runs, mend the ends) — good; the mending is still a table
  of 16 rows, though each is now a few domino identities.
- Motivation: strong — ends move by one element per bit; parity forces the eighth site; the square
  is a chord around its own exponent.
- Uniformity: medium — classes mod 8 (16 with the site), 16 rows, 64 terminal cases.
- Visual: good (chains, runs doubling, dominoes at the ends).
- Exceptions: n ≡ 1 (square at the target, runway reserve at α_p), n ≡ 6 mod 8 (loose 1).
- Computation: the rows and terminal cases were found by search; their proof is a finite list of
  linear identities (hand-checkable, not hand-motivated).
- Generality: high (layer (T) is independent of (C) and (L)).
Verdict: Tier B as a proof; it is the best *explanation* of why scale-invariant designs (G) exist,
but not shorter than G's explicit design for existence.
