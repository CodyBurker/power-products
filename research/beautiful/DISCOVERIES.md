# DISCOVERIES — established results of the beautiful-proof program

Statuses (MISSION §15): LEAN, PAPER, TESTED (domain stated), CONJECTURE, OPEN, REFUTED.
Only LEAN / PAPER / TESTED items belong here; conjectures go to CONJECTURES.md, impossibility
results to OBSTRUCTIONS.md. Newest findings are appended to the log at the end.

Notation: N = 2n. Bases = {x ≤ N : odd(x) ≤ N/4}, in columns k, 2k, 4k, … (k odd ≤ N/4), column
length L(k) = ⌊log2(N/k)⌋ + 1 ≥ 3; column 1 = powers of two. Exponents
E(N) = {x ≤ N : odd(x) > N/4} = odd(N/4, N] ∪ 2·odd(N/4, N/2]. A *tile* = signed zero-sum group
of exponents placed on consecutive cells of one column; its 2-adic contribution D = Σ i·sᵢxᵢ does
not depend on where it starts.

## Baseline (2026-12-19)

### Lean-verified
- The conjecture, all n ≥ 3: `power_products_proven` (master; W1 construction + certificates ≤ 5397).
- Binary Design L: `PowerProducts.DesignL.binaryTheorem` (every n ≥ 4096), library `BinaryDesign/`
  on `exp/binary-final`; audit `scripts/check_binary.sh`. All-n version `power_products_binary`
  (binaryTheorem + certificates 3..4095) written, compile pending the certificate build.
- Binary reduction: columns with zero signed exponent sum + total 2-adic defect 0 ⇒ equal products
  (`BinaryDesign/Compose.lean`; earlier `research/elegant/Binary.lean` `column_design_balanced`).
- 1-D absorber: given a complete sequence of tile sizes (coins 1, 2, 4, levels) and parity, the
  orientations can be chosen with total defect 0 (`Absorber1D` in Compose.lean).
- Split (doubling) facts, `research/elegant_induction/Split.lean` on `exp/elegant-induction`:
  S1 `split_mem/surj/inj`: for N ≡ 0 (mod 8), (x, ±) ↦ 2x ± d(x) (d = 1 for odd x, 2 for x ≡ 2 mod 4)
  is a bijection E(N) × {±} → E(2N); S2 `group_split`: every zero-sum signed group splits into two
  zero-sum children (signs εᵢ with Σ sᵢεᵢdᵢ = 0 exist).
- Universal identities (R6, `research/elegant/Binary.lean`): `gp_ap_balanced`,
  `parallelogram_balanced`, `triple_balanced`. Atom identities of Design L (DesignL.lean §1).

### Established on paper (PAPER)
- R1: |bases| = n + δ, δ = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4) (so |E(N)| = n − δ).
- R3 rigidity: under the column zero-sum rule, for n ≡ 1 (mod 4) the pure binary scheme is
  impossible (one base short); Design L fixes it with the square gadget (p²)^e = p^(2e); for
  n ≡ 2 one cell is surplus (the exponent 1 goes to column 1).
- R4: explicit local rule for the columns of length 3.
- S3 column-length mismatch under doubling: with c_{≥L}(N) = #{odd k ≤ N/2^(L−1)},
  c_{≥L}(2N) − 2c_{≥L}(N) = b_{L−2} − b_{L−1} (bᵢ = binary digits of N): the multiset of column
  lengths at 2N is twice that at N, corrected once per set bit j of N by
  (j+1, j+1) → (j, j+2); for the top bit the two columns are the two halves of column 1.
- Design L v4 (`research/binary_final/ref/PROOF.md`), now fully LEAN.

### Computationally tested (TESTED)
- Doubling chains 64→1024, 72→1152, 88→1408, 120→1920, 104→1664 (`doubling.py`): split all groups,
  one CP-SAT rebalancing per set bit with ≤ 3 helper groups, D by local search: every step worked.
- Binary designs exist for every n in [8, 67] except 9 (CP-SAT); n = 6, 7 infeasible in the binary
  scheme; n = 3, 4, 8, 10–24, 27 by a pure model.
- Explicit families + repair window, n = 10..1500 (≈ 97% first seed).


## Findings log (newest last)

### 2026-12-19, Agent F: foundations verified (`exp/beauty-f`, `research/beautiful/f/FOUNDATIONS.md`, 4a53203)
All PAPER (proofs in that file) and TESTED (ranges there); independent scripts.
- F1 (odd transition). For every even N: E(2N+2) = E(2N) ∪ {2N+1, 2N+2}; bases and columns at
  2N+2 are those at 2N. So n → 2n+1 changes no column: it adds two exponents.
- F2 (split boundary). S(N) = {2x ± d(x) : x ∈ E(N)} has no repetitions and S = E(2N) for
  N ≡ 0; = E(2N) ∪ {N/2, N, 2N+2} for N ≡ 2; = E(2N) \ {N/2+1, N+2} for N ≡ 4;
  = E(2N) ∪ {2N+2} for N ≡ 6 (mod 8).
- F3 (columns). Counting every odd k ≤ N as a column (lengths 1, 2 = exponent cells):
  c_L(2N) − 2c_L(N) = b_{L−2} − 2b_{L−1} + b_L for every even N, every L ≥ 1 (hint H1 confirmed);
  the column of k at 2N is the column of k at N plus one cell on top.
- F4 (type conservation). The split preserves d; each child has its parent's type
  (a, b) = (#odd, #≡2 mod 4); a is even; every triple has type (2, 1) and splits uniquely;
  the number of split sign vectors is σ(a, b) = Σ_q C(b, q)·C(a, a/2 + b − 2q).
- F5 (tile sizes). Sizes 1, 2 impossible; lengths 3, 4, 5 force one tile of that size; size 5
  is necessary; size ≥ 6 never necessary; with {3,4,5} every L ≥ 8 has ≥ 2 decompositions
  (hint H3 corrected: with larger tiles allowed, flexibility starts at L = 6).
- F6 (defects). If each child keeps the parent's relative positions: D(H±) = 2D(G) ± δ,
  δ = Σ pᵢsᵢεᵢdᵢ; co-oriented children keep a balanced design balanced on the split part with no
  correction; flipping one child gives ±2δ (hint H4 confirmed under this assumption only).
- F7 (H2 confirmed). Two exponents with equal d give a zero-sum quad among their children; the
  two children of one element never form a zero-sum group.
- F8 (R1, R3 confirmed; R3 strengthened). |E(2n)| = n, n+1, n−1, n for n ≡ 0, 1, 2, 3 (mod 4);
  for n ≡ 1 (mod 4) every solution, with no design assumption, has a base a with 4·odd(a) > N
  and hence couples two columns through a shared prime.


### 2026-12-19, round 1 (all agents; details and proofs on the branches; see SYNTHESIS_1.md)
- U1 (Agents H, C, D independently; PAPER; TESTED N < 2^13 incl. odd N). The map
  Φ(2^i·m) = {2^i(2m−1), 2^i(2m+1)} on the whole board is injective with image {1..2N} up to one
  lost and one orphan cell per block of 1s of N (D's frontier theorem: K_i(2M) = 2K_i(M) + 1 +
  2(b_{i−1} − b_i); checked by F for M < 2^14). On exponents it is the split, on cells it sends
  column m to columns 2m ± 1 level by level, column 1 to columns 1 and 3. The cell-wise doubled
  design has total torque exactly 4·D(N). "The board 1…2n is two interleaved copies of 1…n,
  torn once per block of binary 1s."
- D-ends (Agent D; TESTED N < 2000). E = one run of consecutive odd numbers ∪ one step-4 run of
  numbers ≡ 2 (mod 4); every transition changes E by ≤ 1 element at each of the four run ends
  (table in d/LOG.md). Δ = |E| − |B| obeys Δ(2N) = 2Δ(N) + 2ε₁ − 4ε₂.
- B-clock (Agent B; PAPER; TESTED N ≤ 8000; cross-checked by F). Charge = size − 4. Packing
  theorem: an inventory (≤ p threes, ≤ q fives, fours free) fits the columns iff
  q − p ≡ ΣL (mod 4) and five linear inequalities hold (SYNTHESIS_1 §1). Exceptional heights
  {3, 5, 6, 7, 11} only. Doubling law for the demands (digit corrections cancel over 4
  generations) and reserve theorem μ' ≥ 2μ − e − K.
- A-propagation (Agent A; PAPER; TESTED chains to N ≈ 2^75). Height law (one rule per set bit);
  Theorem A: with a constant bank of 8- and 9-columns, copy swaps, a feed and ≤ 5 switch flips
  per generation keep all columns packed under N → 2N and N → 2N+2 (given the arithmetic
  interfaces). Alphabet {3, 4, 5} is forced.
- C-shadows (Agent C; PAPER). δ of a twin pair depends only on the 1/2-pattern (shadow) of the
  tile; parity of D(T) is translation invariant ("even tiles") and hereditary; mirrored twins of
  one-parity quads give free ±4, ±8.
- F-forced (Agent F; PAPER unless said). T1 the base set is forced under the column rule (the
  threshold N/4 is not a choice; density 1/2 comes from 3-term identities); T2 for n ≡ 1 (mod 4)
  the square (m², m) is the minimal exception; T4 a triple is never balanced, |D| ≥ 4 with
  equality exactly for {m−2, m+2 | 2m}; T5 column 1 must carry the parity; T9 with minimal
  triples the 6-/7-groups are a forced price; T10 (TESTED N ≤ 176) designs exist with all
  columns of length ≥ 4 self-balanced; N1 corrected (17+19+21 = 27+30).
- G-quads (Agent G; TESTED brute force; made precise by the orchestrator). The AP quad
  {x, x+3d | x+d, x+2d} with side pattern + − − + has D ∈ {0, ±3d, ±4d, ±5d} independent of x.
  Every triple contains a small exponent (odd, ≤ N/2); one orientation has capacity ≈ N/16,
  both ≈ N/10. Design L-lite v1 (no coins, no levels) TESTED n ∈ [1914, 4200].
- E-small (Agent E; TESTED). All solutions for n ≤ 7 enumerated (1, 2, 2, 77, 214 up to side
  swap = half of Hoffman's counts); numbers with a prime factor > N/3 are never bases; one-ratio
  skeletons have base density (3r − 2)/r³ = 1/2 exactly for r = 2.
- Frame (orchestrator; PAPER, elementary; SYNTHESIS_1 §1–§4). A solution = tiling of E (T) +
  inventory fits the heights (C) + Σ D(T) = 0 (L); the three layers are independent. Ladder: two
  AP quads per dyadic step realise every even value up to 10·2^J and replicate under doubling.
- E-round-2 (Agent E; PAPER unless said; `exp/beauty-e`, e/frameworks.md, 6ab6e14).
  K2 "V is the currency": a zero-sum tile has an even number of odd elements, so every tile of
  odd size contains an even exponent; the even exponents are V = {x ≡ 2 mod 4 in (N/2, N]},
  |V| = N/8; hence p + q ≤ N/8 against the demand p + q ≥ N/10 (20% slack, one line). Triples in
  E have exactly three types: s + s′ = v, s + v = b (v < 3N/4), s + b = v (v > 3N/4); one
  arithmetic family has capacity N/16 < 0.082 N, so two types must be mixed. No Skolem/Langford
  theorem is needed (sparse selection). Parity: Σ E(N) is odd exactly for n ≡ 1, 2, 4, 7 (mod 8)
  (TESTED n < 4000) — the parity law T5 is a second mod-4 phenomenon, independent of the count
  classes. Q (quotient tower): a configuration with columns of any length is a solution iff
  D = 0 and the column imbalances form a multiplicative relation ∏ k^{c_k} = 1 among odd numbers;
  Design L's exceptions are the two smallest relations. W: a column's signed exponents are a
  closed walk and the 2-adic contribution is minus its area (reverse or flip negates it).
  Exact solution counts n = 3..10 reproduced (2, 4, 2, 118, 375, 5582, 83995, 1246054 = the
  counts now on Friedman's page, convention: sides unordered, 1^b on either side); the older
  numbers in `research/literature.md` are outdated. K5 (forced exponents = numbers with a prime
  factor > N/3) TESTED exhaustively n = 6..10.
- C-balance (Agent C, round 2; PAPER + TESTED `balance.py`; `exp/beauty-c`, c/BALANCE.md, 8835d80).
  Layer (L) is proved on paper and is memoryless (re-solved from scratch each generation):
  (1) the AP quad with side pattern + − − + has D ∈ {0, ±3d, ±4d, ±5d} independent of x because
  Σs = 0 and Σp·s = 0 (Prouhet–Thue–Morse property); (2) one quad per step 2, …, 2^J (J ≥ 2)
  reaches every even value up to 10(2^J − 1), two per step 20(2^J − 1); (3) every tile of size
  3, 4, 5 in E(N) has an order with |D| < 3N/4, so greedy mirroring leaves |Σ| ≤ 3N/4; (4) parity
  of Σ D = number of odd exponents on odd levels, switched by re-ordering one triple (cost
  ≤ 3N/2); (5) Balance lemma: one triple + two AP quads per step up to 2^J ≥ 3N/40 + 1 give
  Σ D = 0 unconditionally; a power of two always fits the window [3N/40 + 1, N/4 − 4/3] for
  N > 34; the ladder is ≈ 8·log₂ N scattered odd exponents; (6) under Φ a step-d quad becomes
  two step-2d quads with doubled D, the bottom rung is re-cut from 8 consecutive odd children,
  the +2 step changes no rung; ladder elements kept in [σ+2, N−3] have all children in E(2N).
  Correction to SYNTHESIS_1 §2: one quad per scale suffices without the parity switch; two per
  scale make the lemma unconditional. Also: the + − − + pattern cancels any four consecutive
  tiles of a family whose D is affine in the index.
- D-recursion (Agent D, round 2; TESTED, not yet PAPER; `exp/beauty-d`, d/RULES_T.md, cac68d5).
  Layer (T) is recursive for all eight class transitions: tiling(N') = split of the bulk tiles
  ∪ run quads re-cut from the children of the reserves ∪ a fixed gadget on the extreme ≤ 7
  elements of the four chain ends (after n ≡ 1: plus 4 elements near 5N'/8 or 7N'/8). The step
  never reads the old gadget and needs no search at run time; (p, q) changes by ≤ K = 12 against
  (2p, 2q). Verified: 256/256 cases (transition × residue vector × parent class mod 128), each
  tiling checked exactly at 21 sizes up to 2^30; direct solves for every even N' in [344, 8200).
  Caveats: the gadgets were found by search case by case (a 256-case table, 16 representative
  rows); the class n ≡ 1 is carried as a pre-gadget object with two free exponents, and the
  terminal lemma (square p²) for a target n ≡ 1 is OPEN; a base window [n₀, 2n₀+1], n₀ ≥ 172,
  with reserves and inventory margin is needed and not built.
  NEG (PAPER): a repair located at quarter sites (ends, N/2, 3N/4) cannot perform 1 → 2 or
  1 → 3 (parity of elements at α ≡ ¼ mod ½); a site at an odd eighth removes it, key tile
  shaped {N/4, 5N/8, 5N/8 | N/2, N}.
- B-exact (Agent B, round 2; PAPER + TESTED against exact DP; `exp/beauty-b`, b/EXACT.md, 71ec6a7).
  Closes H's discard gap. Theorem E (exact packing, nothing discarded): heights L_i ≥ 3 are filled
  exactly by p threes, r fours, q fives iff each column gets a clock setting z_i ≡ L_i (mod 4),
  −L_i/3 ≤ z_i ≤ L_i/5, with Σz = q − p, Σ|z| ≤ p + q, #{i : L_i ≢ 5z_i (mod 8)} ≤ r. (In a
  column with setting z the odd tiles are |z| of one kind plus neutral pairs 3+5 replacing 4+4;
  spare odd tiles enter as 3+5 pairs and are never dissolved.) Self-contained five-line proof;
  the cited lattice-polygon theorem is no longer needed. Corollary W: an explicit window around
  the canonical point p* ≈ 0.0856 N, q* ≈ 0.0179 N (room ≈ N/410 pairs 3+5, switch pools
  ≈ N/1100). Theorem R (exact reserve along the recursion, "charge copy": children copy the
  parent's setting, a digit split turns z, z into z − 1, z + 1): margins ≥ 24ℓ + 4K + 64 renew
  themselves under both transitions; in tests with D's worst case K = 12 the base must be at
  N₀ ≈ 2^14. Class n ≡ 1 inside the recursion: one virtual cell on top of column 1; terminal
  gadget: column p shortened by 3.
- G-explicit (Agent G, rounds 1–2; `exp/beauty-g`, g/TILING.md, cce2930). Theorem G: an explicit
  tiling for every n with 2n ≥ 6352 — PAPER outline (identities, chain layout, packing "one odd
  tile per column by height mod 4, then quads", balance; threshold by a counting lemma
  |m − N/12|, |F − N/60|, |H − N/120| ≤ ½log₂N + 2 plus a corner check for N ≤ 2·10⁵; cites the
  binary reduction and Design L's cell count), TESTED every n in [2598, 16000] and samples to
  n = 524290 (independent exact check; F re-checked 34 random n). True threshold of the design
  n₀ = 2598. Three identities: AP + AP = AP (both triple runs), domino − domino = 0 (quads, fives,
  coins), the 8-window (six). Against Design L v4: 9 → 4 tile types, ≈ 17 → ≈ 9 inequalities; the
  coin block, the levels, the ξ-run, the third chain and the free parameter c are gone. LEAN
  (`Bank.lean`, standard axioms): block-quad sizes 0, 6, 8, 10; K ≥ 2 quads reach every even
  |t| ≤ 10K; greedy mirroring lemma. Still special: the hole, the square, the exponent 1, one
  parity triple, loose junk in column 1 (so C's balance lemma is not yet a black box there).
  G's own verdict: clean bookkeeping, no new idea (Tier C+); H: ≈ 61, Tier B.
- D2-recursion (Agent D2; `exp/beauty-d`, d/END_LEMMA.md, d/TERMINAL.md, d/RULES_T.md §6–7, 57eb450).
  Run Lemma (PAPER; 1200 random runs): Φ maps a run of m tiles with a linear identity onto a run
  of 2m tiles with the same identity — "the identity holds for every i" is exactly Σσδ = 0, the
  condition that the children form a run. Interval designs are carried with exact interior
  boundaries; only the four chain ends move. Caveat (TESTED): run LENGTHS do not commute with
  doubling (m(2N) − 2m(N) grows like log N), so G's design and the recursion have the same shape
  but not the same parameters; the inventory drift is what B's Theorems E and R absorb.
  The 16 recursion rows are now PAPER: they depend only on N' mod 8 (mod 16 with an eighth site;
  the mod-256 dependence was a search artifact), checked on whole classes at 33 sizes up to 2^40
  and exactly for every N' ≤ 8192; valid for every N' > 148. Every row tile is a domino quad, a
  chord s_{c−i} + s_{c+i} = v_c, or a relation among the sites N/4, N/2, 5N/8, N (and 1) whose
  small defect is paid by a domino. End Lemma: two parity conditions (tiled Olo elements even;
  tiled odd elements even) are necessary (PAPER) and, in classes 0, 1, 3, sufficient (TESTED; a
  finite list of identities per class; 26 vectors open in class 2, unused); the parity lemma is
  D's eighth-site obstruction. Counts: the bulk inventory doubles exactly and the gadget
  contributes γ = (n3, n5) ∈ {(1,0), (0,0), (0,2), (0,2), (1,0), (1,1), (0,1), (0,2)} for the
  transitions 0→0, 0→1, 1→2, 1→3, 2→0, 2→1, 3→2, 3→3: K_p = 2, K_q = 4 (not 12).
  Terminal lemma for n ≡ 1 solved in all 64 cases (PAPER per case): the exponent e near p² (or
  N/4 + 1) sits on the square and column p carries a chord (e − d) + (e + d) = 2e, a piece of
  2–4 cells; needs run-quad runways around p², maintained as ancestor windows of p².
  D2's verdict: Tier B as a proof; the best explanation of why scale-invariant designs exist; not
  shorter than G's explicit design as an existence proof.


## Round 4 opening (orchestrator, 2026-12-20)
* **Design L completely LEAN** on exp/binary-final (e06c2c2): `power_products_binary`
  (Design L for n ≥ 4096 + certificates 3..4099), `scripts/check_binary.sh --full` passed.
* **Class invariant of quad closure (PAPER, three lines).** For odd a, b, c, d with a + b = c + d
  the pairs {a, b}, {c, d} are both of mixed class mod 4 (sum ≡ 0) or both of equal class
  (sum ≡ 2): the number of elements ≡ 1 (mod 4) is even. For y, y′ ≡ 2 (mod 4): a + b = y + y′
  forces {a, b} mixed (exactly one element ≡ 1), a + y = b + y′ forces a ≡ b (0 or 2). Hence for
  every quad tiling of a set X ⊂ O ∪ V: #{x ∈ X ∩ O, x ≡ 1 mod 4} ≡ #(sum-type mixed quads) mod 2.
  Consequence: two odd free runs of the same class cannot be repaired through O-hosts; G's open
  closure case is an invariant, and the cure is to control run parities by construction.
* **Even-run closure (PAPER).** A union of even runs with |X| ≡ 0 (mod 4) that contains a
  V-domino {w, w+4} with {w+1, w+3} free is tiled by quads: dominoes of one chain pair up
  (equal differences); a left-over pair of dominoes, one per chain, is the nested 5-window quad.
* X (interim): 256 → 514 composes end to end; 514 → 1028 fails by a triple deficit (79 available,
  ≥ 85 needed); no local move creates a triple (every triple needs a small odd and an even
  element): reserves must live inside the tiling.

## Agent LN — the frame is LEAN (exp/beauty-ln b18ade1; re-checked by the orchestrator 2026-12-20)
`research/beautiful/ln/` (TileFrame, Columns, Balance, Assemble + three instances; imports only
`PowerProducts.Basic` and Mathlib; `bash research/beautiful/ln/build.sh` ≈ 45 s; axioms exactly
propext, Classical.choice, Quot.sound; no sorry). All LEAN:
* `solution_of_tiling (n) (T : Tiling n) : Nonempty (Solution n)` — a list of placed zero-sum tiles
  + valid "pieces" (1^z, (p²)^e = p^(2e)) + one permutation of 1..2n + Σ D = 0 gives the spec's
  solution. Special classes are data, not theorems.
* `columns_perm`, `mem_frameExps` — bases are the disjoint union of the columns; exponents are the
  two chains O and V. `solution_of_columns` — the column form (blocks stacked from `start k`).
* `balance_blocks`, `packing` — layer L (greedy + bank of AP quads, signs/orders produced by the
  theorem) and the head-tile packing 0, 5, 6, 3 by L mod 4.
* `solution_of_columns_balanced` — the target shape for Tiling v3: hypotheses are fit, exact use of
  numbers, a greedy-ordered list F of zero-sum blocks with even ΣD, and K ≥ 2 AP quads;
  **Σ D = 0 is derived, not assumed**. Instances n = 16 and n = 32 by `decide`.
Remaining for M6 (LN's list): define the v3 layout as functions of n (blocked on the closure
rule, M2); `hnum` (exact cover by ≈ 12 runs; the bulk; `BinaryDesign/Cover.lean` reusable);
blocks → columns with the counting lemma; ordering and parity of F; glue to certificates.

## Round 4 results (recorded 2026-12-20 ~02:00 UTC)
* **Two search-free constructions** of the tiling (COMPARISON.md): G's v3.1 (TESTED claim
  [726, 20000], committed evidence to 8000, orchestrator's re-run in progress; table not derived)
  and CL's slide design (Theorem 4 PAPER: all parities by congruences; TESTED [262, 3000] with
  14 small square failures; full sweep in progress).
* **CL (exp/beauty-cl, CLOSURE.md).** T1 a quad is a centrally symmetric 4-set; X is a union of
  quads iff it has a perfect matching in which every difference occurs evenly often. T2 the
  tiling group of O ∪ V modulo quads is Z/4 ⊕ Z/2 via (|X| mod 4, |X ∩ O| mod 2): the only
  additive obstructions are "4 | |X|" and "evenly many odd elements"; everything else is reach.
  T2′ type law (the orchestrator's invariant, made precise): #sum-type mixed quads ≡
  #{x ∈ X ∩ O, x ≡ 1 mod 4}; so the window quad is forced when the O-domino count is odd.
  T3 closure of even unions (dominoes, re-cut, hole pair, one window quad). T4 the run parities
  depend only on n mod 8 and three slides make all free runs even; the square is a hole in R1.
  T5 the non-multiples of 4 in an interval are a union of quads iff their number is ≡ 0 (mod 4)
  and evenly many are odd — independent of Power Products. N1 no congruence criterion for
  far-apart odd runs (reach). N2 exact mirror symmetry of the free set is impossible; in the
  flush layout the parity of P cannot be slid. All PAPER (CL's proofs; review RV running).
* **SQ (exp/beauty-sq 84823af).** The 21 historical failures reproduced; all n ≡ 5 (mod 16); cause:
  R1 odd and unrepairable, cured by the h-shift, not by the square search. The reviewer's rule
  p² ≤ n is NOT a cure on top of v3.0's h (1239 failures in [265, 20000]); with h chosen so that
  R1 is odd it has 14 failures, all n ≤ 437. Lemma SQ (PAPER): the largest odd square ≤ n lies in
  R1 for n ≥ 770; it sits at an odd offset (hole pair needed) iff n ≡ 1 (mod 8), because every
  odd square is ≡ 1 (mod 8). Why a square is admissible: the design controls the parity of
  exactly one run next to n, that run is ≈ N/12 long, odd squares near n are ≈ 2.8√N apart.
* **LN round 2 (exp/beauty-ln 48e5cc3, LEAN).** `solution_of_inventory`: tiles as one inventory
  (T3, T5, T6, Q, pieces), head tiles assigned by usable height mod 4, the number of quads
  derived from a board count; instance n = 32. Counting: `card_frameExps`, `card_bases_mod4`
  (#bases(2n) = n, n − 1, n + 1, n for n ≡ 0, 1, 2, 3 mod 4), `card_height`, `card_height_approx`.
  Correction to TILING3 §1: #bases − #exponents = 0, −2, +2, 0 (not 0, −1, +1, 0).
* **X final (exp/beauty-x 422aaef).** Engine with exact checks; base N = 512 with reserve; one
  chain 512 → 526296 (10 generations, all classes) realized exactly; three other runs died
  (two-sided packing region, search repairs losing triples, generic square position).
  Obstructions: X1 no local move creates a triple (every triple has exactly one even element and
  a small odd; PAPER); X5 the reserve must be two-sided. Conservation laws: C1 Φ preserves each
  tile's profile, so profile counts double exactly; C2 small-odd budget p ≤ |S| − (waste),
  p + q ≤ N/8. Verdict: the recursion needs more machinery than the explicit construction; kept
  as explanation.
* **U interim (exp/beauty-u, UNIFY.md).** Lemma P (PAPER): four (exponent, level) corners of a
  parallelogram with signs + − − + contribute exactly 2^(aq + bp), the polar form of
  Q(e, ℓ) = eℓ; zero-sum tiles, the adjustable quad {0, ±3d, ±4d, ±5d}, the three orders of a
  triple (a parallelogram with a ghost corner at exponent 0), mirroring and "triples are never
  balanced" are corollaries. Every tile is a set of dominoes with signed differences summing to
  0 (six: 4 − 2 − 2). Ruler board: 1..N as the interval (N/2, N] with towers; height class =
  lowest non-zero hex digit. Non-locality: ≥ N/48 − O(log N) odd tiles must join exponents more
  than N/12 apart, so a macroscopic interval structure is forced. U's verdict so far: Tier B.

## Round 5 results (2026-12-20 ~02:40 UTC)

**Agent N (narrative, exp/beauty-n 018225d) — PRELIMINARY discovery aid.** Six deliverables
(`n/FIVE_SENTENCES.md`, `ONE_PAGE.md`, `NARRATIVE.md`, `EXAMPLE.md`, `STORYBOARD.md`,
`CONCEPTS.md`) and an independent re-implementation `n/scripts/build.py` from CL's text.
* TESTED: the selected construction passes every n in [438, 8000]; the general rules already work
  at n = 39 (worked example with all 78 numbers), first passing n per class mod 8:
  80, 81, 130, 83, 68, 93, 78, 39.
* **Compression candidate P1, "free sixes"** (TESTED by N on [438, 8000]; orchestrator's extension
  to 20000 and samples to 10^6 running): delete the six block, identity I3 and slide (t). A six is
  one pair of difference 4 and two consecutive O-dominoes, (w+4) + x + (x+4) = w + (x+2) + (x+6),
  taken from the free set after the closure. Then only the fold and the slide are laid out, R2
  and R3 merge, and fives and sixes each absorb one pair of difference 4. Orchestrator's check
  of the alternative "a six = two triples": impossible in this layout (it needs a = 9N/120 > N/16,
  the fold's b would exceed N).
* P2: "after (h) the only gap that can be odd is the top gap of each track, and the leftover is
  its top element" (= CL's laws L2, L3) replaces the n mod 8 table in the exposition.
* Verdicts (N): B (understandable without extensive casework) yes with two limits (layout shown
  not derived; a dozen inequalities trusted); C (animation) not yet, close — adopt P1 + P2;
  score 67/100 as selected, 73/100 with P1 + P2.
* Decision (orchestrator): the current slide design is verified in Lean first (M6); P1 is
  compression candidate no. 1 and replaces nothing until kernel-checked (adjustment 4, rule 8).
  CL derives its parity/closure statement (`cl/FREE6.md`).

**Agent RV (review, exp/beauty-rv, draft ad7e19f).** Independent implementation from the text;
E1: CL's Theorem 3(b) is false as stated (X = {13, …, 23 odd} ∪ {18, 22}, f = 2); gaps G1–G6
with fixes (missing inequalities; |X| ≡ 2F mod 4 not derived; balance constants were v3.1's:
κ = 4(c + h + ι); tile orders unspecified; frame lemma must cover the square piece).

**Lean (exp/slide-lean), all re-built by the orchestrator unless marked.** LC: Lemma C3
(`Slide/Count.lean`). LN round 4: Chains, Families, Board, DBounds, LayoutBlocks. LA: Layout
(definitions), Spec (seven specs as decidable statements), Main (`slide_theorem` conditional on the
obligations; agent's report). LN round 5 (agent's report, to be re-built): `Slide/Balance.lean` —
all balance hypotheses of `solution_of_inventory_unsorted` for LA's inventory for any `Params`
(`balance_slide`, `solution_of_slide`, `kappa_eq`, `bank_of_numeric`), `LN/ClosureExplicit.lean`
(`closure_explicit`), `closure_slide`, `T5_exps`.

**Agent CL final (exp/beauty-cl cbf5176), 02:50 UTC — all PAPER/TESTED.**
* Sweep record closed (COMPARISON.md §4): [262, 20000] 1 failure (n = 265, no admissible odd
  square); 131 samples to n = 10^6, 0 failures; parities to 10^7, 0 violations.
* Theorem 3(b) corrected after RV's E1 (blocks counted outside the window, one more block);
  RV's G1–G6 answered (`cl/RESPONSE_RV.md`). New explicit step (RV's G2): **|X| ≡ 2F (mod 4)**,
  i.e. the board congruence 3m + 2F + 2H + 1 + 2ε ≡ n + ι (mod 4) — now LEAN in LN's
  `Slide/Parity.lean` (`parity_obl`, agent's report).
* **Verdict on the owner's F₂ / graph hypothesis (adjustment 3 §2–3, `cl/PARITY.md` §7):** for the
  proof of the fixed design it adds complexity (the Lean parity proof is 148 lines of linear
  arithmetic; the graph cannot produce the second-level bit — the count mod 4 and the forced window
  quad live in Z/4 ⊕ Z/2); for designing and explaining it helps (three conservation laws replace
  two eight-row tables; it predicted free sixes = "contract edge (t)"; it explains why two binary
  choices suffice). The general closure theorem A/B/C is packaging: only C (= Theorem 3) has
  content, matching LA's ParitySpec / PositionSpec / closure lemma. Recommendation: one picture and
  three laws in the manuscript; plain arithmetic in Lean.
* **Free sixes (`cl/FREE6.md`, `free6.py`)**: same numbers, two blocks and slide (t) removed;
  R23 = [τ+2c+2h+2, b_low−2]; |X| ≡ 2(F+H) (mod 4); pairs ≡ F + H; needs H + k′ blocks outside
  the window; identity (w+4) + x + y = w + (x+2) + (y+2) for ANY two O-dominoes, so fives and
  sixes both cost one pair of difference 4; no margin shrinks (TESTED n in [4096, 10^6], 995905
  values, 0 violations of parities, count and positions; cross-checked with N's build on
  [438, 1500]). Costs: sixes become outputs of the closure; window quad in the middle of R23;
  balance for the variant has no proof yet. Orchestrator's end-to-end sweep of N's `--free6`
  build: [8001, 14000] 0 failures; samples to 262155 0 failures (rest running).

**Agent G final (exp/beauty-g 490a918), 03:20 UTC.** `g/PROOF.md` §0–§10: complete PAPER proof
(a candidate argument, the blueprint of the Lean development) of the slide design as fixed by
`Slide/Layout.lean`, for n ≥ 4096: closed forms per n mod 8, Lemma C3 in LC's Lean form, position
rows P1–P7 and bank rows B1–B3 as integer linear inequalities with worst-case margins at N = 8192
(binding: B3, c ≥ N/32, margin 69.8; no row forces a larger threshold), coverage lemmas, |D| table
in LN's block orders, hypothesis-by-hypothesis map to `solution_of_inventory_unsorted`. TESTED by
`proof_check.py` on every n in [4096, 30000] + samples to 10^6. G1–G3 of v3.1 superseded; G4
(hand example) is answered by N's n = 39. Unexplained observation: over [4096, 30000] the window
quad and the parity switch are each used exactly 12953 times (half of the values: both are parity
bits of n mod 16-type classes — to be explained in the manuscript).
