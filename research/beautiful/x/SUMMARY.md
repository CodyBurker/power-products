# Agent X — SUMMARY (hybrid engine, O4). Round 2, 2026-12-20

Files (all in `research/beautiful/x/`): `engine.py` (framed state; exact packing; exact check of
the ORIGINAL statement; transitions n → 2n, 2n+1 with bounded CP-SAT repair; ladder re-cut;
Agent C's balance lemma as stated; B's Theorem E; inventory steering), `run_base.py`,
`run_base2.py` (base with prescribed (p, q)), `run_chain.py`, `inv_sim.py` (D2's recursion at
inventory level, exact packing), `feas.py`; data in `data/` (`base_N*.json.gz`, `chains.jsonl`
= one line per transition with all recorded quantities, `inv_scan_d8.txt`). Log: `LOG.md`.
Python is a discovery aid: nothing here is more than TESTED unless marked PAPER.

## 0. Verdict
- **Compatible over long chains when the base carries a reserve, but not robustly (TESTED).**
  From one base at N = 512 (inventory fixed to an inv_sim survivor), 7 chains were run; every
  produced state (46 transitions) was realised and checked exactly against the original
  statement. Seed 1: 512 → 1026 → … → 526296 (10 generations, classes 0,1,3,3,3,3,2,1,3,2,0),
  reserve 2 → 1144, doubling. Seed 3: to 131386 (8 generations). Three chains FAILED:
  (a) the all-doubling chain 512 → … → 32768 → 65536 (0 → 0): exact packing, need (Δp, Δq) =
  (0, −12) after the local repair; B's lower margins were 33 (the exact region is two-sided:
  too many fives is as fatal as too few triples, and the only local moves found are
  (−3,+1), (−1,−1), (−2,+2) — none raises p, none removes fives at fixed p);
  (b) seed 2: the search repairs lost triples in 9 of 11 steps (Δp = −1 … −9 against 2p), the
  reserve fell to 0 and the chain died at 32784 → 65570 (0 → 1): the randomly placed square p²
  left its tile partners at generic positions (C5), no local re-tiling; (c) the first seed-1
  attempts (fixed by two invariants, below).
- **Small bases fail:** every base I can build at N ≤ 262 has reserve 0 and dies in ≤ 2 steps;
  local repairs can never create the missing triples (§2 (1)-(2)).
- **Forced invariants found by failures** (all already in D2's rules): z in an end window; the
  exponent 1 loose on column 1 for n ≡ 6 (mod 8); repairs that reach all four ends (a single end
  cannot rebalance an odd number of elements near α = 1); eighth sites after n ≡ 1 (used once,
  65786 → 131574); the square in a structured position (D2's runways), not anywhere.
- **Recommendation:** the recursion needs base + two-sided packing reserve + fixed end rows (my
  search repairs drift: they lose triples; D2's rows have γ₃ ≥ 0) + structured square — more
  machinery than G's explicit construction. Keep it as an EXPLANATION via the conservation
  laws below.

## 1. Conservation laws (the explanatory results)
Notation: S = odd ∩ (N/4, N/2] ("small odds"), L = odd ∩ (N/2, N], V = 2·odd ∩ (N/2, N]
(evens); E = S ⊔ L ⊔ V; |S| = |V| = N/8 + O(1).
- **C1 Profile conservation (PAPER).** Φ: x ↦ 2x ± d(x) preserves x/N up to O(1/N) and the
  class odd/even, hence maps S → S, L → L, V → V of 2N (only the odd x = N/2 can cross into
  L). So every child tile has the same profile (size, #S, #L, #V) as its parent, and the number
  of tiles of each profile exactly doubles in the bulk. (Type conservation F4 is the coarse
  version: profiles are finer.)
- **C2 Small-odd budget (PAPER).** Every zero-sum triple in E(N) contains exactly one even
  and at least one small odd. Proof: a + b = c with a ≤ b < c ≤ N gives a ≤ N/2, and E has no
  even element ≤ N/2, so a ∈ S; a zero-sum tile has an even number of odd entries, and three
  evens would give a + b > N ≥ c. Hence **p ≤ |S| − #(S in non-triples) − #(triples s + s′ = v)**,
  and with E's lemma (every odd-size tile contains an even) p + q ≤ |V| = N/8.
- **C3 Slack doubles (PAPER from C1).** The small-odd slack σ = #(S inside 4-tiles) and the
  waste w = #(triples s+s′=v) are profile counts, so σ(2N) = 2σ(N) + O(1), w(2N) = 2w(N) +
  O(1) (O(1) = end gadgets). With the packing reserve (B's μ' ≥ 2μ − e − K), these are the
  quantities that double; everything else in the inventory is pinned.
- **C4 Torque ×4 and inventory ×2** (F6, B): known; listed for completeness.
- **C5 Site balance (D's NEG, confirmed by the engine).** Every zero-sum tile satisfies
  Σ sign·(x/N) = O(1/N), so a lone element at a generic position α cannot be tiled with
  neighbours at α only; the free exponent must sit at a rational site (end of a chain).

## 2. The six questions of MISSION_ADJUSTMENT_2 §4
1. **Triple deficit 514 → 1028 (TESTED, exact accounting).** Supply: 2·41 = 82 child triples,
   minus 3 children containing elements that leave E(1028) (the Olo/Clo ends: 257, 514, 1030) =
   79. Demand: every exact packing at 1028 needs p ≥ 85 = f₃(1028) (65 columns of height 3,
   4 of height 7, 8 of height 6). 85 − 2·42 = +1 is the frontier digit correction; 2·(42 − 41) =
   +2 because at 514 the square gadget shortened column 13 from 6 to 3 (one triple fewer needed
   there, two more needed after doubling); +3 lost end triples. Deficit 6, and C2 explains why
   it cannot be paid: all 65 small odds at 514 were already in odd tiles (σ = 0). The steering
   search found 2290 moves (−3, +1), 148 (−1, −1), 103 (−2, +2) and no move with Δp > 0.
2. **Scarcity of small odds = C2 + C3 (PAPER).** Conservation under Φ is C1; under the end
   gadgets it changes by O(1) per transition (D2's rows: n3 ≤ 1).
3. **Arithmetic reserve indefinitely?** Inequality (PAPER from C1/C3 + B): if a generation
   consumes at most K_S slack small odds (new triples) then σ' ≥ 2σ − K_S, so σ ≥ K_S is
   self-renewing; likewise B's μ' ≥ 2μ − e − K. TESTED: reserve 2 → 1144 along seed 1, but it
   is consumed when the repairs lose triples (seed 2) and the LOWER margins are not enough:
   exact packing also needs room on the upper side (spare 4+4 slots for extra fives, B's
   Theorem R pools) — chain (a) died with lower margin 33. The reserve must be two-sided. Obstruction at small N: max reserve ≈ N/260, consumption per generation up
   to ~popcount + 3, so bases below N ≈ 500 are sporadic (inv_sim: even N₀ ∈ [150, 700], depth
   8: 83 of 276 survive, last failure 678, no complete window [N₀, 2N₀+2] below 700).
   OPEN: a complete window (needs the scan above 700; inv_sim says every N₀ ∈ [1000, 1040]
   survives depth 6).
4. **Ladder self-replicating with spares (TESTED, PAPER by C's §3).** Base: 2 rungs of step 2,
   1 rung per step 4..2^J; after one doubling 2 rungs per step (rung children are 2 rungs of
   double step; the bottom rung is re-cut from the 8 consecutive odd children of one step-2
   rung; surplus rungs are released as ordinary quads). No ladder rung was ever broken by a
   repair (0 cases); C's balance closed every generation; no spare elements from outside needed.
5. **Exact packing with the terminal square (TESTED).** Class-1 states with a genuine square
   (p², e, 3-cell piece S on column p; column p shortened by 3 in Theorem E) realised and
   checked exactly: 256 → 514 (p = 13, S = 310 + 350 + 366 = 2·513) and 512 → 1026, and the exits
   1026 → 2054 (1 → 3) work. The square is built by the same local search (r ≤ 5). D2's chord
   piece (2–4 cells) is not implemented. Caveat: a shortened gadget column changes f₃ (item 1).
6. **Initial configuration (TESTED; the exhibited one is not sufficient for all paths).** N = 512 (n = 256): tiling + exact packing (inventory
   (46, 9), reserve 1) + ladder + C balance, built by CP-SAT in 111 s with the inventory fixed to
   an inv_sim survivor, realised and checked exactly. Not built: D2's end discipline in the base
   (my z is placed by search, kept at the ends afterwards). Below: 256, 260, 262 exist but have
   reserve 0 and die (engine); N ≤ 128 cannot carry a ladder (forced inventory).

## 3. Obstructions met (assumptions)
- X1 (TESTED): bounded local re-tiling cannot raise p when σ = 0 (C2 makes it a theorem: any
  re-tiling of a union U has #triples ≤ #(S ∩ U) − #(S ∩ U in non-triples)).
- X2 (TESTED): z at a generic position: the next class-2 transition has no zero-sum re-tiling
  among ≤ 8 neighbouring tiles (C5). Fixed by z ∈ end windows.
- X3 (PAPER, = F's T5): n ≡ 6 (mod 8): #odd(E) is odd with 1 included, so 1 cannot be inside a
  tile; D2's loose 1 on the top cell of column 1 is forced.
- X4 (TESTED): base N ≤ 128: inventory forced and no room for a ladder.
- C's lemma: no counterexample; boundary case outside its hypothesis: the class-2 tile with the
  exponent 1 ({1, 205 | 206}, N = 260, min |D| = 204 > 3N/4).
- Theorem E vs exact composition CP-SAT: 0 disagreements on every realised state.

## 4. Candidate invariant Q(n) (CONJECTURE; tested domain = the chains in data/chains.jsonl)
Tiling of E(N) by tiles of sizes 3–5 with z in an end window (n ≡ 0, 3), 1 in a tile (n ≡ 2
mod 8) or loose (n ≡ 6 mod 8), a square gadget (n ≡ 1); ladder 2 rungs per step 2..2^J, 2^J ≥
3N/40 + 1; exact packing with min B-margin ≥ c·log₂N; small-odd slack σ ≥ c′. Q(n) ⇒ Q(2n),
Q(2n+1) by split + local repair of ≤ 8 tiles at the four ends + C's balance: TESTED along the
chain above only. What remains to be proved: the bounded repair at the ends (D2's rows do this
at layer T), the self-renewal inequalities with explicit constants, and a base window.

## 5. For the other agents
- Anyone simulating inventories: the base must carry γ_old of a transition INTO its class,
  else the element count is wrong mod 4 and every n ≡ 0, 4, 6 (mod 8) base dies at once.
- D2: no counterexample to your rows; the engine's failures X2, X3 are exactly your invariants.
- G: C2 makes "triple capacity" a budget of small odds; s+s′=v triples waste one each.
