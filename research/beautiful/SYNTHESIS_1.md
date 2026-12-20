# SYNTHESIS 1 — after round 1 (orchestrator, 2026-12-19 ~23:50 UTC)

Sources: the round-1 files on `exp/beauty-a` … `exp/beauty-h` (read them with
`git fetch -q origin && git show origin/exp/beauty-<x>:research/beautiful/<x>/SUMMARY.md`), and the
owner's `MISSION_ADJUSTMENT_1.md`. Status labels as in RULES.md. Statements marked (orch) are the
orchestrator's own and are **not yet independently checked**: attack them.

## 1. The unifying abstraction: three layers that do not interact

Notation: N = 2n; E = E(N) exponents (odd part > N/4); base columns k·2^i (k odd, 4k ≤ N);
column 1 = powers of two. A *tile* is a zero-sum signed group of exponents, of size 3, 4 or 5,
with an order of its elements; D(T) = Σ (position)·(sign)·(exponent), positions 0, 1, 2, ….

**Frame lemma (orch; PAPER, elementary).** Suppose
- (T) E minus one exponent z is partitioned into tiles (classes n ≡ 0, 3 mod 4; the other two
  classes are in §4);
- (C) the tiles can be placed on the columns: every column k ≥ 3 is a stack of whole tiles, and
  so is column 1 without its cell 1 (levels 1..t); z sits on the cell 1;
- (L) Σ_T D(T) = 0.
Then the pairs (cell, exponent) with the tile signs are a solution for n.
Proof: zero sum per column kills every odd prime. The exponent of 2 is Σ level·sign·exponent;
inside a zero-sum tile the offset of the tile cancels, so the tile contributes D(T) wherever it
sits; the cell 1 has level 0 (and 1^z = 1). ∎

The three conditions are independent of each other:
- (T) is pure arithmetic about the set E: no columns, no levels.
- (C) is pure geometry: tiles of equal size are interchangeable, so only the **inventory**
  (p = number of 3-tiles, q = number of 5-tiles) matters. Agent B's packing theorem (PAPER;
  TESTED every even N ≤ 8000; cross-checked by Agent F on 468 728 random instances) says exactly
  when an inventory fits a multiset of heights: q − p ≡ ΣL (mod 4) (the *clock*: a 3 turns a
  4-hour clock back, a 5 forward) and five linear inequalities
  p ≥ f₃, q ≥ f₅, p + q ≥ n₁ + 2n₂ + n₃, 3p + q ≥ n₁ + 2n₂ + 3n₃ + 4n₆, p + 3q ≥ 3n₁ + 2n₂ + n₃.
  For the true heights (column 1 counted as height t) these read, asymptotically (orch, computed
  for N = 2^10 … 2^16): p ≥ 0.0823 N, q ≥ N/64, p + q ≥ N/10, 3p + q ≥ 0.2646 N, p + 3q ≥ N/7.5;
  the cheapest point is (p, q) ≈ (0.0823 N, 0.0177 N). No exact layout is ever needed.
- (L) depends only on the tiles and their internal orders, not on where they sit.

Consequence for the whole program: **Design L, Design L-lite and the doubling recursion are three
ways of supplying layer (T)**; layers (C) and (L) can be proved once, as two lemmas.

## 2. Layer (L): the ladder (orch; PAPER sketch, value sets checked by brute force)

- Agent G's observation, made precise: the quad {x, x+3d | x+d, x+2d} (an arithmetic progression,
  outer against inner) placed with the side pattern + − − + or − + + − has
  D ∈ {0, ±3d, ±4d, ±5d}, independent of x. (Other side patterns give values depending on x.)
- Two such quads of step d reach every multiple of d in [−10d, 10d].
- **Ladder lemma.** If the tiling contains two AP quads of each step d = 2, 4, 8, …, 2^J, the
  ladder alone realises every even value of absolute value ≤ 10·2^J (greedy from the top step).
- **Balance lemma.** Mirroring a tile (reversing its order) negates D. Choose mirror or not for
  the non-ladder tiles greedily (always against the running sum): |Σ| ≤ M = max |D(T)|. A triple
  {s, v | b} has D ∈ ±{v − s, 2s + v, s + 2v} of both parities (never 0: Agent F's T4), so one
  triple fixes the parity. Hence (L) holds as soon as 10·2^J ≥ M + (parity move), M = O(N).
- **The ladder replicates itself.** The children of an AP quad of odd numbers with step d are two
  AP quads of step 2d (children of x + kd are 2x + 2kd ∓ 1), with doubled values. The 8 children
  of a step-2 quad are 8 consecutive odd numbers and can be re-cut into two step-2 quads. So "two
  quads per scale" at N becomes "two quads per scale" at 2N after one re-cut: the coin purse
  doubles its own denominations. (Design L's coins 1, 2, 4 and levels 8, 16, 4c are a hand-made
  version of this.)
- Why something like the ladder is unavoidable: T4 (a triple is never balanced, |D| ≥ 4),
  T11/C4 (no tile alphabet makes every tile self-cancelling: the even exponents run out,
  N/8 + N/192 > N/8). So a nonzero total has to be steered; quads are the cheapest steerable tile.

## 3. Doubling in the frame (PAPER + TESTED, Agents H, C, D, F, A, B)

- Φ(2^i·m) = {2^i(2m − 1), 2^i(2m + 1)} acts on the whole board (U1 = C3 = frontier theorem):
  exponents x ↦ 2x ± d(x), cells (k, i) ↦ (2k ± 1, i), column 1 ↦ columns 1 and 3. It is
  injective and its image is {1..2N} up to one lost and one orphan cell per block of 1s of N.
- Layer (T): every tile has two child tiles (S2, LEAN); types are conserved (F4).
- Layer (C): the inventory doubles exactly; the demand doubles up to digit corrections that
  cancel over 4 generations (B's doubling law); a reserve μ ≥ 4·(binary digits) + 4K + 7 is kept
  forever (B's reserve theorem, μ' ≥ 2μ − e − K). Agent A's Theorem A is the constructive,
  visual version (copy swaps, a constant bank, ≤ 5 switch flips per generation). In the frame,
  column 1 is an ordinary column, so A's interface (F) and obstruction N-A2 disappear.
- Layer (L): co-oriented children give exactly 4·Σ D (F6, U1); the ladder moves up one scale.
- What is **not** automatic (the arithmetic interface, the real open problem):
  (i) the four ends of the exponent chains move by ≤ 1 element per transition (D's end table;
  F2 residue table); (ii) the free exponent z has two odd children (parity law T5: an odd number
  of odd exponents forces one untiled odd exponent); (iii) n → 2n + 1 adds 2N+1, 2N+2 and no
  column (F1); (iv) the classes n ≡ 1, 2 (mod 4).
  Tools: any two "dominoes" of equal difference form a quad (H2/F7: children of one exponent are
  a domino of difference 2d; chain neighbours are dominoes too), e.g. {b+2, 2z−1 | b, 2z+1};
  runs are split-invariant and re-cuttable (H8); a five is an off-by-2 triple plus a domino
  {s, v, x | b, x+2} with s + v = b + 2.

## 4. The four residue classes in the frame (orch; consistent with R1, T1, T2, H7)

Count the cell 1 separately and let 1 be an honorary exponent: E⁺ = E ∪ {1}, B⁻ = base cells
other than 1. Then |E⁺| − |B⁻| = 2, 4, 0, 2 for n ≡ 0, 1, 2, 3 (mod 4):
- n ≡ 0, 3: leave out {1, z} (the pair 1^z);
- n ≡ 2: nothing is left out: the number 1 is an exponent inside a tile, e.g. {1, v | v + 1};
- n ≡ 1: leave out {1, z} and two more: an exponent e sits on a square p² (forced and minimal by
  T2); column p then carries one tile a + 2e = b + c on three cells.
In every class column 1 contributes one ordinary column of height t to layer (C).

## 5. Ruled out — do not spend more effort here

- Every tile self-cancelling (C4, T11): impossible for any alphabet. → steer a global sum.
- R4 (minimal defect) preserved by the split (T10b), R4 everywhere for N ≡ 4, 6, 12, 20 mod 32
  (T8), canonical history-free packings (N-A3), pair-local corrections at heights 3–6, 8 (T7),
  odd tiles created from the children of quads (B), designs closed under n → 2n+1 inside the
  column rule (T6/T7: n ≡ 1 needs the square).
- Doubling without a reserve: dies at the first positive digit correction (B: N₀ = 512 → 4096).
- Z-designs with a different threshold (T1: the base set is forced).

## 6. Open problems for round 2 (owner's allocation in brackets)

- **O1 Explicit tiling, "L-lite in the frame" [35%, Agent G; forcedness by Agent F].** Give
  layer (T) directly: families of triples (one identity s + v = b, two orientations) and fives,
  quads from dominoes, a ladder; (p, q) inside B's polytope (≈ 18% slack against the triple
  capacity ≈ N/10: a *single counting argument with room*, instead of Design L's exact counts
  and layouts); all four classes. Then: which pieces can still be removed, and can every piece be
  shown forced (T1, T2, T4, T9, T11, capacity)?
- **O2 Recursive tiling [35%, Agent D; engine by new Agent X].** Q(n) = "a tiling with margin
  μ in B's polytope and a ladder". Prove Q(n) ⇒ Q(2n) ∧ Q(2n+1): the eight class transitions,
  each a bounded re-tiling at the chain ends; show the repairs keep the margin and the ladder.
- **O3 Balance layer [Agent C].** Complete proof of §2 including parity, the bound M, existence
  and disjointness of the ladder inside E, and replication under Φ.
- **O4 Compatibility [Agent X].** An executable end-to-end engine with an exact check against the
  original statement, run over long random chains through all classes; record every failure.
- **O5 Adversarial review and storyboard [Agents F, H].** Attack §1–§4; H writes the
  "discover it with the presenter" storyboard and scores the candidates.
- **O6 Independent representations [15%, Agent E].** Continues.
- Formalization: nothing new yet (the frame lemma is close to `BinaryDesign/Compose.lean`; B's
  packing theorem is a short, stable Lean target once O1 or O2 closes).

## 7. On the owner's proposed direction (reasoning, as requested)

I agree, with one sharpening. The hybrid is not a third proof next to L-lite and the recursion:
in the frame of §1 the adjustable quads (layer L) and the interchangeable tiles (layer C) are
shared lemmas, and L-lite and the recursion differ only in how they produce the tiling (T). So
the cheapest route to a *complete* simplified proof is O1 (explicit T + the two lemmas), and the
route to the *explanation* ("why does a tiling exist?") is O2. Both are pursued; O1 is the
baseline to establish first, O2 the deeper target (owner's §5: do not settle).
Risks: (a) O2's eight transitions may be bookkeeping-heavy (then the recursion stays an
explanation of the bulk and O1 carries the proof); (b) the ladder needs AP quads up to step
≈ N/10 disjoint from the triples' material: to be checked in O1/O3; (c) B's packing proof relies
on a cited lattice-polygon theorem for the no-discard version: the "with discard" version used
here has a self-contained staircase proof, to be re-checked by H.

## 8. Errata and review findings (2026-12-20, after Agents C, D, E, G, H reported)

- §1 (C), **discard gap (Agent H's review, h/REVIEW_ROUND2.md)**: B's packing theorem is correct
  and self-contained in its "with discard" form, but the frame cannot discard: every exponent
  must sit on a cell, and unused odd tiles can in general NOT be re-cut into quads (at N = 32,
  666 of 1398 disjoint (3-tile, 5-tile) pairs cannot). Layer (C) therefore needs an *exact*
  statement: either the inventory is generated exactly (explicit tiling: one odd tile per column
  by L mod 4, as in G's TILING.md), or a surplus lemma (neutral packs {3,5}, {3,3,3,3},
  {5,5,5,5} replacing 2, 3, 5 fours of one column). Open for the recursion; assigned to B.
- §2: the parity move is large (the parity-changing order of a triple has |D| = 2s + v between
  N and 3N/2). Use Agent C's statement (c/BALANCE.md): one triple + two AP quads per step up to
  2^J ≥ 3N/40 + 1; one quad per step suffices when no parity switch is needed.
- §4, class n ≡ 1: the tile a + 2e = b + c on three cells of column p is not translation
  invariant (its three cells sum to ∓2e): it must sit at the bottom of column p, with
  L_p − 3 ∈ {0} ∪ [3, ∞).
- Frame lemma: state t ≥ 3 and the class restriction explicitly (H). Otherwise confirmed (H),
  with a fully explicit worked example at N = 64 (h/REVIEW_ROUND2.md).
- Layer (T), two sources now exist: G's explicit tiling (g/TILING.md: Theorem G, 2n ≥ 6352,
  PAPER outline + TESTED; alphabet 3, 4, 5, 6 with one odd tile per column, so no packing theorem
  is needed) and D's recursive tiling (d/RULES_T.md, TESTED; table found by search; terminal
  lemma for n ≡ 1 and base window open).
- Orchestrator's observation (to be checked): **the two are the same object.** A run of triples
  (s + 2i) + (v − 4i) = (b − 2i) is given by three intervals of the chains, and Φ maps a chain
  interval [a, b] onto the interval [2a − d, 2b + d]; so the children of a run of m triples are,
  as a set, a run of 2m triples (re-cut), exactly as for run quads. An *interval design* (the
  chains cut into intervals, grouped into runs) is carried by Φ to an interval design whose
  interior boundaries are exact images; only the four chain ends move (D's end table). G's
  formulas describe the scale-invariant picture directly; D's recursion says why it is
  scale-invariant and why rounding errors never accumulate.
- Scores after round 2 (Agent H): Design L 45 (Tier C); explicit tiling ≈ 61 (Tier B); recursive
  tiling ≈ 66 as a target (Tier B, not a proof yet). For Tier A (≈ 75–80) H asks for: chain ends
  mended by one domino identity instead of a table; n ≡ 1 and n ≡ 2 each by one visibly forced
  move; clock + exact packing; a small base; the ladder presented as the quad identity itself.
- §4 corrected by Agent F's attack (f/ROUND2.md, 50d8dc0; exact CP-SAT model of the frame,
  every solution converted back to pairs and checked as integers; feasible for every even N in
  [18, 160] except N = 20, the class n ≡ 6 (mod 8) under the old rule, and four timeouts):
  (a) n ≡ 2: "1 inside a tile, nothing left out" is IMPOSSIBLE for n ≡ 6 (mod 8) (parity: all of
  E ∪ {1} tiled needs an even number of odd elements). Fix: 1 is a loose exponent on a column-1
  cell (as in G's design and D's "column-1 single"), or another base cell is dropped and the
  pair 1^z kept with z even. (b) n ≡ 1: the special piece in column p must be allowed 3, 4 or 5
  cells (for 34 values N ≤ 346 every usable square has a column of height 4 or 5), and its level
  is part of the data (it is the one piece that is not placement independent). (c) The frame
  lemma hides a parity constraint: z is odd exactly when n ≡ 4, 7 (mod 8). (d) Hybrid: no
  transition is pure doubling (1–2 leftover elements always force a re-tiling); at small N
  exactly one inventory packs and the doubled inventory misses it, so the recursion must start
  above B's reserve threshold; the balance layer never failed. Smallest framed solutions:
  N = 24, 18, 36, 22 for n ≡ 0, 1, 2, 3 (mod 4).
- Forcedness chain (Agent F, PAPER, for the storyboard): odd parts cancel → zero-sum groups have
  ≥ 3 members, so the base set is forced (density 1/2) → height-3 columns force a + b = c and a
  second scale → height-5 columns force a five → a triple is never balanced, so steering across
  tiles is forced → not every tile can cancel itself (T11) → the smallest placement-independent
  coin is a quad with pattern + − − + → parity forces the free pair 1^z → n ≡ 1 forces the
  square → n ≡ 2 uses the number 1 → both triple orientations are forced (each holds ≤ N/16,
  ≈ N/15 are needed). Not forced: the ladder as such, the exact inventory, the triple families.

## 9. Adversarial review R (2026-12-20; `exp/beauty-r`, r/SUMMARY.md, a502c72)

Independent reviewer, own code. CONFIRMED: B's Theorem E and Corollary W (513 height multisets,
own brute force); C's AP-quad values, ladder, greedy, parity and the bound |D| < 3N/4 for tiles
inside E(N); D's end table, Run Lemma, γ table; D2's 16 rows as tilings (every N' of each class
in [40, 40000)); the 64 terminal cases as tilings; the frame lemma end to end on X's tilings at
N = 256, 260, 262 (packing and balance redone, exact integer products).
Gaps and errors, with repairs:
- B-G1: Theorem R's paper margins (≈ 24ℓ + 80) put the paper threshold near N₀ ≈ 2^20; 2^14 is
  computation only. B-G2: the board for n ≡ 6 (mod 8) (loose 1, column 1 of height t − 1) is
  missing. B-G3: the terminal piece has 2–5 cells. "Total height changes by ≤ 2" needs the
  virtual-cell convention.
- C1: the 3N/4 bound fails for tiles containing the number 1 (e.g. {1, v | v+1}, |D| ≈ N) and
  fixed items cannot be mirrored; repair: start the greedy from the exceptional value,
  M' ≤ N, final bound unchanged. C2: "one rung per step plus one spare" does not replicate the
  two-per-scale ladder the unconditional lemma needs; repair: two per scale plus two spares, or
  three rungs at the top scale (reach 20·2^J − 10 ≥ 3N/2 + 10). C3: the tiling layer must
  supply the ladder (disjointness is not enough).
- D1 (real, repaired by R): the eighth-site rows need the 4-block aligned ≡ 1 (mod 4), which
  depends on N' mod 32; shifted-block tilings found and checked for all four rows.
- D2 (ERROR): "R = 1 reserve quad suffices" is false (3→3 then T0 into 3→2 leaves none);
  R = 2 is closed; rows then valid for N' > 212. D3 (ERROR): eighth-site reserves must be
  carried in every class, not only for n ≡ 1; the 7N/8 site is never used. D4: the third
  step-2 quad per generation for the ladder is not in Q(n).
- **D5 (substantial): the terminal step for n ≡ 1 needs runways at α_p = p²/N, which depends on
  the target; many targets share one base, so the base would need runways everywhere or an
  insertion lemma — neither exists.** Smallest repair: handle targets n ≡ 1 (mod 4) by the
  explicit design.
- Missing for a complete inductive proof: a base window satisfying every invariant (none
  exists yet), D5, and the small repairs above.
Consequence: the recursion is currently an explanation with PAPER components, not a proof; the
explicit design (G, Tiling v3) carries the candidate proof.
