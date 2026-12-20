# Agent G (Simplification of Design L) — log

Branch `exp/beauty-g`, directory `research/beautiful/g/`. Labels: LEAN, PAPER, TESTED, CONJ, NEG.

## 2026-12-19 ~23:00 UTC — start

Read RULES, MISSION §1–5 and §12, STATE, Design L v4 (`ref/PROOF.md`, `ref/verify.py`,
`ref/DESIGN.md` on exp/binary-final), absorber note (exp/elegant-absorber).
Baseline copied: `verify_L.py` = `research/binary_final/ref/verify.py` (exp/binary-final), unchanged.

Observations (component by component; details in SUMMARY.md):

1. **E = S ⊔ U** where U = {x ∈ (N/2, N] : 4 ∤ x}. V = 2S is exactly the set of x ≡ 2 (mod 4) in
   (N/2, N]. So there are really two chains: O = odd (N/4, N] (step 2) and V (step 4); S and B are
   one chain. The six of Design L is "the six exponents of an 8-window [y, y+7], y ≡ 1 (mod 4)".
2. **Every triple contains an element of S** (B+B, B+V > N; V+V ≡ 0 mod 4; B−B, B−V < N/2).
   A triple is s together with a U-domino (v, b) with |b − v| = s: A-run b − v = s, C-run v − b = s.
   One identity, two orientations.
3. **Capacity of one orientation (PAPER, sum argument):** t A-triples (s+v=b) need
   3σ + 4(t−1) ≤ N − 1, so t ≤ N/16; t C-triples (s+b=v) need t ≤ (τ−σ+2)/4 ≈ N/16. The odd
   columns number m ≈ N/12 (exactly Σ_{L odd} N/2^{L+1} asymptotically). Hence two orientations
   are forced. Joint A+C capacity, from the sums, is ≈ N/10.
4. **Sixes cannot be two triples (asymptotic, PAPER sketch):** demand would be m + 2H ≈ N/12 +
   N/60 = N/10, exactly the joint capacity; no slack for lower-order terms.
5. **Block quads are natural coins:** {x, x+3d | x+d, x+2d} has the position-independent sizes
   {0, 3d, 4d, 5d} (TESTED by brute force over all 24 orders), so the odd block quads (d = 2)
   have sizes 0, ±6, ±8, ±10; K ≥ 2 of them reach every even number of absolute value ≤ 10K.
   This replaces the coin block (coins 1, 2, 4), and with a single greedy pass replaces the
   levels 8, 16, 4c.

First implementation `lite.py` (Design L-lite v1: no coin block, no levels, dominoes → quads in
two chains, bank = odd block quads): TESTED, no failure for n in [4096, 4200]; for n in
[100, 4096] the last failure is n = 1913 (all failures are layout collisions "element not free",
i.e. the chain inequalities, never the absorber). Wider sweep running.

## 2026-12-19 ~23:50 UTC — lite v2

* v1 sweep finished: every n in [1914, 20000], 0 failures, max junk 11.
* Fives borrowing any free odd domino ("pool", removes ξ): threshold drops from 1914 to ≈ 322
  (all failures above 110 are n ≡ 1, p² collisions).
* c = |S| − m − ε (S used exactly: A-run, e, C-run, top c free): works, with the square root
  constant moved from 87/128 to 84/128 = 21/32 (the window for p² is now ≈ [7N/12, 2N/3]).
  Constants tried (TESTED, n ≤ 8000 step 4, n ≡ 1): 80 → last failure 2597, 82 → 1441,
  83 → 1053, 84 → 829, 85 → 3381, 86 → 7957.
* v2 = pool + cnat + 21/32 + strict paper asserts: no failure in [830, 2000]; parity switch used
  for 286/570 n in [830, 1400).
* Chain inequalities of v2 in closed form: (V) m + 2H + ε ≤ |S|; (O1) τ+2c+2 ≤ x₀−1 (and p²
  window); (O2) 2a + 8H + 4ε + 1 ≤ σ; (O3) 4a ≤ N + 1 − 3σ; (F) F ≤ a. Hand derivation from
  the dyadic count bounds (m ≥ K₃+K₅+K₇−1 ≥ 21N/256 − 4, m ≤ 11N/128 + 4.5, H ≤ 9N/1024 + 2.5,
  F ≤ 9N/512 + 2.5, |S| = N/8 ± 1): (V) N ≥ 536; (O1) N ≥ 683; (O2) N ≥ 547; (O3) N ≥ 784;
  (F) N ≥ 536; p-window upper end p² ≤ x₀ − 3 needs m ≥ K₃+…+K₁₁ − 1 and then N ≥ ≈ 5632.
  The p-window is the only tight one (crude bound gives x₀ ≥ 21N/32 + N/102 − 55).
* Bank lemma and greedy lemma written in SUMMARY.md R2 (PAPER).
* NEG notes: capacity per orientation ≤ N/16 (PAPER); 3+3 for sixes is first-order critical
  (N/10 = N/10) under A/C-only triples (heuristic; SSV triples might add capacity).

## 2026-12-20 ~00:20 UTC — Bank.lean (LEAN)

`Bank.lean` (compiles with `lake env lean`, no sorry/admit/native_decide; `#print axioms`:
propext, Classical.choice, Quot.sound): `blockQuad_sizes` (the four orders of {x, x+6 | x+2, x+4}
give sizes 0, 6, 8, 10 for every x), `bank` (K ≥ 2 coins from {0, ±6, ±8, ±10} reach every even t,
|t| ≤ 10K; induction on K, base K = 2 by 21 cases), `greedy` (items each ≤ B + sum of the later
ones: signs exist with |r + Σ ±d| ≤ B, from any start |r| ≤ B + Σ d). Together: the absorber of
lite v2 is LEAN modulo the bookkeeping that the design's items satisfy the hypotheses.

## 2026-12-19 (round 2; note: earlier entry times "~23:50", "~00:20" were guesses — the true clock
was ~23:15–23:30 UTC)

* Orchestrator's round-2 brief (SYNTHESIS_1, MISSION_ADJUSTMENT_1): recast lite in the three-layer
  frame. Delivered TILING.md: counting lemma (Lemma C) + margin table; tiles from three identities.
* Square rule changed to the constant-free-looking p² ≤ 5N/8 (middle of the window (7N/12, 2N/3)).
* `counts.py`: Lemma C error ≤ 0.31·log₂N on all even N ≤ 20000 and sampled N ≤ 2·10⁶.
* `ineq.py 100 200000`: last failing N per inequality at a corner of the error box:
  (O1p) 6350, (J) 4094, (Bk) 2402, (Lv) 1836, (O1) 906, (V) 884, (O2) 884, (F) 850, (O3) 780.
  So N₀ = 6352 for the paper proof.
* Agent E's facts integrated: V-currency = my (V); single AP family capacity N/16.
* Decision: keep the six (S-free, local) rather than {3,4,5} with S-free two-scale fives;
  reason in SUMMARY §2.

* tiling.py: every n in [2598, 16000] 0 failures (+ products mod 5 primes); samples up to 524290 ok;
  100..6000: failures above 763 only n ≡ 1 (p² collision), below 764 paper conditions (Lv)/(O1).
  lite v2 sweep stopped at n = 25000 (0 failures in [830, 25000]).
* Agent C's balance lemma (BALANCE.md) noted in TILING §6: not directly applicable while column 1
  holds loose junk (sizes up to (L₁−1)N); the C-triple bridge plays the role of the upper rungs.
* Full big-int product comparison is too slow for n in the thousands (pure Python); replaced by
  residues modulo five primes; the exact test remains the prime-exponent balance.

## 2026-12-20 ~00:30–01:30 UTC — round 3 (Tiling v3: column 1 tiled, no junk)

* Orchestrator's round-3 brief: make column 1 an ordinary column; TILING3.md self-contained;
  tiling3.py; list of removals; the Φ question.
* Classes (F's ROUND2 A2/A3/T5 used): cell 1 carries z (n ≢ 2 mod 4; parity forced), 1 is an
  exponent in {1, v ‖ v+1} (n ≡ 2 mod 8), 1^(2^t) (n ≡ 6 mod 8, top of column 1 removed).
* Fives shifted by 4 (b + 4 = b_{i−2}, pair of difference 4): the hole becomes a free domino.
* New: closure of the free set by I2 only — z = top of an odd run; odd runs paired by a sum
  repair {u, w ‖ y, y′} or a difference repair (two equal pairs) with y, y′ at offsets
  (even, odd) of an even host run; the *domino swap* (O pair + V pair, equal sums; smallest case
  the 5-window quad {w, w+4 ‖ w+1, w+3}) fixes |free O| mod 4 (the class invariant).
* Observation (PAPER): above N/2, E = integers ≢ 0 mod 4; 8-windows are sixes, 5-windows
  [w, w+4] (w ≡ 2 mod 4) are quads, 16-windows split into 3 quads.
* First sweep: all closure failures above n = 629 had the S-top run R1 odd (R1 is alone in S: no
  host). Fix: shift the C-run's b′ by h ∈ {0,1} so that c is even (then |R1| = c + 2h is even).
  p² = odd square nearest to 5N/8 (fallback: next nearest; used only for n ≤ 629).
* TESTED: every n in [262, 3000] (data/tiling3_3_3000.txt); sweep 3001..20000 running.
* Φ: the interval picture is Φ-invariant at density level; the exact design is not (heights
  shift by one under doubling, head tiles cycle quads → five → six → triple → quads; boundary
  discrepancies O(log N)).

## 2026-12-20 ~01:30–03:30 UTC — round 3, v3.1 (rule-based closure)

* v3.0 search sweep finished: every n in [262, 20000], 0 failures; in [3001, 20000] no variant
  was ever used (the h-shift alone cured the 21 failures of bb02613).
* R's review (C1–C3) answered in TILING3 §7.1.
* Owner's adjustment 2 (closure must be a rule): new layout v3.1 — A-run flush at N − 1, C-run
  S[1/4,1/3] × V[5/6,1] → B[7/12,2/3], sixes under C v′. Free set = P, Q1, Q2, domino, W.
  Discovery: all parities/classes are functions of n mod 8 (m ≡ #cells mod 2) → 8-row table.
  Gadgets: neighbour quad (square), 1-triple at Q1∩W, P-host quad, window quad.
* tiling3.py rewritten (no search; obligations raise); old version kept as tiling3_search.py.
  v3.1 TESTED every n in [726, 3000]; failures ≤ 725 only (square window at small N).

## 2026-12-20 ~04:00–06:00 UTC — round 3b: PROOF.md for CL's slide design

* Owner's adjustment 3: CL's slide design primary; v3.1 fallback. Owner's adjustment 4 (relayed):
  Lean-first; PROOF.md is the blueprint; threshold n ≥ 4096; integer forms; align with LN/LC.
* bounds.py: every position/bank inequality linear in m, F, H; worst case over n mod 8 and the
  0/1 slides with LC's Lean C3 constants → αN − βt − γ with α > β/630; margins at N = 8192:
  P3 128 (binding), P2 171, P7 172, P6 176, P1 197, P4 275, P5 352, B2 308, B1 1786. Holds for
  N ≥ 4096 too.
* proof_check.py: search-free build from the formulas; first bug was mine (block-start of the
  empty top block), fixed before the sweep. Sweep [4096, 30000]: all pass.
* Observations: hole pair only for n ≡ 1 (mod 8); window-quad count = parity-switch count over
  the range (unexplained).
* PROOF.md §0–§10 pushed in three commits; TILING3: LN correction + G1–G4 status paragraph.
* Slide/Layout.lean appeared on exp/slide-lean (36bce07). Its closure choices differ from my first
  draft (per-run AP quads + leftover pairing; re-cuts = first AP quads; hole pair last in pairs4;
  LN's block orders; M = 15N). Realigned proof_check.py, bounds.py (B3 for M = 15N; P7 now only
  |R4| ≥ 0) and PROOF.md §3.2, §5.3–§5.5, §7, §8, §9. Sweep [4096, 30000] rerun: all pass.
  Binding margin now B3 (69.8 at N = 8192).
* Samples to 10^6 (138 values) and every n in [2048, 4095]: all pass (Layout-aligned).
