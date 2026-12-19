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
