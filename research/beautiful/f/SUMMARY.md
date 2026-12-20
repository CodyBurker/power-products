# Agent F — SUMMARY (structural impossibility, adversarial testing). Round 1, 2026-12-19/20

Files: `FOUNDATIONS.md` (verified foundations), `THEOREMS.md` (T1–T10 with proofs), `LOG.md`.
Scripts: `foundations*.py`, `negs1.py`, `r4match.py`, `selfbal2.py` (+ `selfbal.py`, slower),
`check_b_packing.py`; data in `data/`. Z = column rule (every odd k ≥ 3 has zero signed exponent sum).

## 1. Foundations (all confirmed; FOUNDATIONS.md)
R1 (TESTED n ≤ 20000), S1 with exact boundary table for N mod 8 and for 2N+2, S2 with the exact
number of splits σ(a,b) and **type conservation** (odd → odd, 2 mod 4 → 2 mod 4), S3/H1 for every N
and every L, the odd transition (changes no column; adds 2N+1, 2N+2), H2, H4 (precise placement
assumption P; co-oriented children: D(2N) = 4D(N) exactly). H3 corrected (flexibility from L = 6;
size 5 necessary, ≥ 6 never necessary for sizes). R3 strengthened (holds for all solutions, T2).
Also re-verified: Agent D's frontier theorem (M < 2^14), Agent B's packing theorem on 468 728 random
(multiset, p, q) instances (B had tested only instance multisets): 0 mismatches.

## 2. Strongest results
- **T1 (PAPER)** Under Z the base set is forced (= B(N) for n ≡ 0, 3; B(N) minus one cell for n ≡ 2;
  impossible for n ≡ 1): the threshold N/4 is not a design choice. Density 1/2 is the arithmetic of the
  3-term identity: with minimal identity size m the exponent density would be 1 − 2^{−(m−1)} − (m−1)/2^m
  (1/4, **1/2**, 11/16 for m = 2, 3, 4).
- **T2 (PAPER, any solution)** n ≡ 1 (mod 4): ≥ 2 odd parts have nonzero exponent sum; exactly 2 forces
  them to be powers of one m. The square gadget (m², m) is the minimal possible exception.
- **T4 (PAPER)** Length-3 columns never self-balance; |D| ≥ 4 (N ≢ 2 mod 8) with equality iff
  {m−2, m+2 | 2m} with the sum in the middle = the R4 rule. R4 is *forced* by minimality.
- **T5 (PAPER)** Parity: column 1 must hold #odd exponents ≡ total (mod 2) (odd iff n ≡ 1, 2, 4, 7
  mod 8); an odd new element can never be absorbed by re-tiling alone.
- **T8 (PAPER + TESTED N ≤ 3000)** R4 on all length-3 columns is possible iff N mod 32 ∉ {4, 6, 12, 20};
  for N ≡ 6 mod 32 (n ≡ 3 mod 16, N3's class) two odd paths have no perfect matching.
- **T9 (PAPER)** Small exponents S = odd ∩ (N/4, N/2], |S| = 2c₃ ± 2; no triple inside one dyadic scale;
  with R4 everywhere, all but ≤ 3 columns of length 6 / 7 must be single 6- / 7-groups. Avoiding them
  costs total length-3 defect ≥ t(t+1). This is why Design L has 6-groups (and R7 7-gadgets).
- **T10 (TESTED every N ≡ 0, 6 mod 8 in [16, 176] and N = 200; 256, 302 UNKNOWN at 240 s)** Designs exist with every column of length ≥ 4
  2-adically self-balanced, length-3 columns ±4 and |D₁| ≤ 4 (strong variant for N ≡ 6 mod 32):
  **global correction is not necessary**. Split ≠ minimal defect (gaps double), PAPER.
- **T11 (PAPER N > 2115, TESTED 496 ≤ N ≤ 40000)** NEG for Agent C's "all tiles self-cancelling":
  if every length-5 column and every single-6-group length-6 column is self-cancelling, the needed
  evens (≡ 2 mod 4 exponents) are ≥ N/8 + N/192 > N/8 available — for ANY tile alphabet. A linear
  number (≳ N/384) of non-self-cancelling tiles is unavoidable; their δ (|δ| ∈ {1,2}) must be signed.
- **T3, T6, T7 (PAPER)** sizes {3,4,5} necessary and sufficient as inventory; N1 corrected (false for
  size 5: 17+19+21 = 27+30); doubling corrections at lengths 3, 4, 5, 6, 8 are never pair-local (need a
  reserve; B made this quantitative); no family of Z-designs is closed under n → 2n+1 (n even lands in
  n ≡ 1 mod 4), and a gadget is never inherited.

## 3. Obstructions met (assumptions stated in THEOREMS.md)
Z forbids n ≡ 1 (T1/T2); length-3 columns forced unbalanced (T4); R4 impossible on N ≡ 4,6,12,20 mod 32
(T8); triples impossible in one dyadic scale and small scale exhausted (T9); parity forces column 1
(T5); pair-local doubling corrections impossible at lengths 3–6, 8 (T7).
**Obstructions that disappear when an assumption is dropped:** T4/T10 — balance becomes local if
only the length-3 columns pair up; T9 — 6/7-groups disappear if one pays 2-adic defect; T2 — any
single square m² ∈ (N/4, N] suffices (exists for N ≥ 16); T8 — one non-R4 triple suffices.

## 4. Architecture I believe in most
A *local* proof: R4 on length-3 columns (forced by minimality), universal self-balanced tiles on all
taller columns (D = 0 tile by tile, e.g. (x+4, −x, −(x+12), x+8)), length-3 columns cancelled in
reversed pairs, column 1 as parity/±4 absorber, square gadget for n ≡ 1 mod 4. No global absorber.
Scorecard (honest, unproven): simplicity 7, motivation 7, uniformity 6, visual 8, exceptions 6,
computation-independence 5, generality 5 → ≈ Tier B; correctness confidence: TESTED only (N ≤ 174).
Open: universal self-balanced families for sizes 5, 6, 7 that tile the long columns uniformly.

## 5. For the other agents
- Do not try to make the split preserve R4/minimal defects (T10b); co-orientation already preserves
  the total balance exactly. Anti-oriented R4 children cancel exactly (δ = 0).
- The n ≡ 3 (mod 16) family is the canonical hard residue for local rules (T8, N3).
- Column 1 is forced to carry parity (T5); every n → 2n+1 step must touch it or the gadget.
- Agent C: fully automatic balance by self-cancelling shadows is impossible for N ≥ 496 (T11);
  the lengths 3, 5, 6 alone already use all N/8 even exponents.
- 6/7-groups are a price, not an accident (T9).

Branch `exp/beauty-f`.

## Round 2 (2026-12-20) — attack on the three-layer frame; forcedness. Details: ROUND2.md
- **Frame lemma (SYNTHESIS_1 §1): correct** for n ≡ 0, 3 (PAPER); exact CP-SAT frame solutions
  (`frame.py`, every solution re-checked by exact products) exist for every even N in [18, 160] except
  N = 20 (small), n ≡ 6 mod 8 (parity, A2), and UNKNOWN at 96, 100, 102, 118 (solver time) — smallest N per class:
  n≡0: 24, n≡1: 18, n≡2: 36, n≡3: 22.
- **NEG A2 (PAPER):** §4's n ≡ 2 rule ("1 inside a tile, nothing left out") is impossible for
  n ≡ 6 (mod 8) by parity; use another dropped cell (e.g. top of column 1). (G's design is not
  affected: there 1 goes to the free column 1.)
- **NEG A3:** §4's n ≡ 1 rule (3-cell piece in column p) fails for 34 values N ≤ 346 (column p of
  every square has height 4 or 5); allowing a 3/4/5-cell piece fixes it. A4: that piece is not
  zero-sum, so its D depends on its level (the one exception to placement independence).
- **B1/B2:** AP-quad values {0, ±3d, ±4d, ±5d} confirmed; quads are the smallest translation-
  invariant (coin) tiles — forced. Capacity of the ladder vs triples/fives: compatible (PAPER).
- **Forcedness chain C1–C11** for the storyboard (each obstacle forces the next tool), incl. new
  C11: triples need two orientations (each holds ≤ N/16, ≥ N/15 needed).
- **Hybrid compatibility D1–D2:** every transition must re-tile ≥ 1 child tile (parity of z, new
  elements); TESTED arithmetic repair radius 1–2 tiles; but at N ≤ 48 exact packing forces 4–5
  re-tiled tiles of 6–12 (packable inventories are single points): the hybrid must start above
  B's reserve threshold. Layer L never failed.
- **D3:** G's `lite.build` independently re-checked (sympy, prime by prime) for 34 random n in
  [3175, 20000]: 0 failures.
