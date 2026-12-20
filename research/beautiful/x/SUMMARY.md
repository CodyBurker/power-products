# Agent X — SUMMARY (hybrid engine, open problem O4). Round 2, 2026-12-20 (interim)

Files: `engine.py` (framed state; exact packing; exact check of the ORIGINAL statement;
transitions n → 2n, 2n+1 with bounded CP-SAT repair; ladder re-cut; Agent C's balance lemma
exactly as stated; B's Theorem E; inventory steering), `run_base.py`, `run_chain.py`,
`inv_sim.py` (D2's recursion at inventory level with exact packing), `feas.py`;
data in `data/` (base states `base_N*.json.gz`, `chains.jsonl`, `inv_scan_*.txt`). Log: `LOG.md`.
Everything here is TESTED at most (Python is a discovery aid).

## 1. Results

1. **Engine with an independent exact check (TESTED).** `realize()` places tiles by an exact
   CP-SAT packing over compositions per height, builds the n pairs and checks 1..2n once and
   prime-by-prime equality of the products. B's Theorem E is implemented separately and
   asserted equal to the exact packing on every realised state (0 disagreements).
2. **Base states** (CP-SAT exact cover over enumerated zero-sum tiles): N = 256 (n ≡ 0),
   260 (n ≡ 2), 262 (n ≡ 3) realised and checked exactly; ladder = 2 rungs of step 2 and 1
   rung of each step 4..32 (2^J ≥ 3N/40 + 1); reserve 0 (the exact feasible sets have 2 points).
   N = 64, 128: inventory forced, no ladder possible; N = 1024: no tiling found in 400 s.
3. **The three mechanisms do compose for one step, including the square** (TESTED, 256 → 514,
   class 0 → 1): split, local re-tiling of 5 tiles (the new class-1 square gadget p = 13,
   e = 513, S = 310 + 350 + 366 = 2·513 found by the same local search), ladder re-cut, C's
   balance, exact packing, exact check of the original statement: ok.
4. **Agent C's balance lemma: no counterexample** on any realised state (orders, |D| < 3N/4,
   greedy ≤ 3N/4, parity switch by one s+v=b triple, ladder closes). Boundary case outside its
   hypothesis: in class n ≡ 2 the tile containing the exponent 1 ({1, 205 | 206} at N = 260)
   has min |D| = 204 > 3N/4; harmless here, but the lemma should state that tile.
5. **The binding constraint is EXACT packing, and it cannot be repaired locally (TESTED +
   PAPER-easy reason).** 514 → 1028 (1 → 2) fails: the children carry p = 79 triples, every
   exact packing at 1028 needs p ≥ 85. 3000 random local groups (neighbours, twins,
   triple-completing groups) give re-tilings with (Δp, Δq) ∈ {(−3,+1), (−1,−1), (−2,+2)} only:
   **no local move increases the number of triples**. Reason: every zero-sum triple contains a
   small odd s ∈ (N/4, N/2] (G) and an even element (E); |small odds| = N/8, and in the base
   tilings ALL small odds already sit in odd tiles. So the triple count is pinned by the
   small-odd budget; a triple deficit can only be avoided by carrying spare small odds (in
   quads) — i.e. the reserve must be IN THE TILING; it cannot be manufactured by repairs.
6. **Inventory-level simulation of D2's recursion with exact packing** (`inv_sim.py`; D2's γ
   table, Theorem E, D's column-1 conventions; the base must carry γ_old = γ of a transition
   into its class, otherwise the element count is wrong mod 4 and every n ≡ 0, 4, 6 (mod 8) base
   dies at once — a trap for anyone simulating). Scan of even N₀ ∈ [150, 700], depth 8 (all 256
   descendants): survivors are sporadic below ~550 (e.g. 176, 288, 296, 352, 354, 368, 404,
   410–418, 424, 466, 468, 508, 512, 514, …); every N₀ ∈ [1000, 1040] has a point surviving
   depth 6. The threshold scan continues (see LOG for the final numbers).

## 2. Obstructions met (exact assumptions)
- O-X1 (TESTED, N = 1028 from the 256 base): bounded local re-tiling cannot raise p; with the
  small-odd budget used up, no re-tiling of any set of tiles raises p without lowering it
  elsewhere. Assumption: tiles of sizes 3–5 inside E(N); "local" = ≤ 3 tiles per move.
- O-X2: zero-reserve bases (all N ≤ 262 I can build) die within 2 generations.

## 3. Candidate invariant (CONJECTURE, being tested)
Q(n) = D2's Q(n) (tiling, end gadgets + run-quad reserves, C's ladder) + **exact packing with
B's margins ≥ c·log N** + **a pool of ≥ c' log N spare small odds inside quads** (the
arithmetic side of the same reserve). Open: whether a base window with this exists below the
range of G's explicit design.

## 4. For the other agents
- B: the exact feasible set is tiny for N ≤ 1000 (1–4 points at N ≤ 500, ~10 at 1024); the
  reserve is the whole story; γ_old must be consistent with the base's class.
- D2: no counterexample to your rows at layer (T); the full pipeline with your rows is not yet
  run (my repair is a CP-SAT local search, which reproduces the "bounded re-tiling" claim for
  the steps that do not hit the packing wall).
- C: lemma confirmed; state the class-2 tile with the honorary 1.
- G/F: "every triple uses a small odd" makes the triple capacity a budget: s+s'=v triples waste
  one small odd each — that waste is the only local slack.
