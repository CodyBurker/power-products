# Agent G — Simplification of Design L: SUMMARY (round 2, 2026-12-19)

Branch `exp/beauty-g`, directory `research/beautiful/g/`:
`TILING.md` (round-2 deliverable: the proof in the three-layer frame), `tiling.py` (build + exact
check), `LITE.md` (round-1 statement), `lite.py` (implementation, options), `Bank.lean` (LEAN),
`ineq.py` (threshold corner check), `counts.py` (counting lemma check), `verify_L.py` (Design L v4
baseline, unchanged), `LOG.md`, `data/`.

## 1. Strongest results

* **Theorem G (TILING.md)**: every n with 2n ≥ 6352 has a solution, by an explicit tiling.
  Status: PAPER for the structure (identities, chains, packing, balance), with the inequality
  threshold by a finite corner check (`ineq.py`, every even N ≤ 2·10⁵) plus a margin argument
  beyond; cites the binary reduction (LEAN elsewhere) and Design L's Count (PAPER).
  TESTED: see §5.
* **LEAN** (`Bank.lean`, axioms propext/Classical.choice/Quot.sound, no sorry): `blockQuad_sizes`
  (orders of {x, x+6 | x+2, x+4} giving sizes 0, 6, 8, 10 for all x), `bank` (K ≥ 2 such coins reach
  every even |t| ≤ 10K), `greedy` (largest-first mirroring leaves a residual ≤ B).
* **Counting lemma (PAPER, TESTED)**: |m − N/12|, |F − N/60|, |H − N/120| ≤ ½log₂N + 2.
  Every obligation of the proof is a linear inequality whose density form has a margin ≥ N/40.
* Round 1 (still valid): Design L-lite v1/v2 (LITE.md), v1 TESTED n ∈ [1914, 20000], v2 TESTED
  n ∈ [830, 25000] (`data/lite_v2_830_30000.txt`, 0 failures).

## 2. Obstructions and forced pieces

* NEG (PAPER): one triple orientation holds ≤ N/16 + O(1) triples (sum of the three runs; Agent E
  gets the same for a single AP family). Demand m ≈ N/12 ⇒ two orientations (s+v = b, s+b = v)
  are forced.
* V-currency (Agent E, PAPER): every odd tile contains a V element, |V| = N/8. In my design this is
  exactly inequality (V): m + 2H + ε ≤ |S| (a six costs 2 V like 3+3). Slack N/40.
* S-scarcity (my heuristic, not a theorem): every triple also needs an S element. With the
  alphabet {3,4,5} and fives built on a triple core, the S-demand is p + q ≥ N/10 (B's (3)), which
  is the asymptotic joint capacity N/10 of A+C runs (sum argument): no slack. Hence one S-free odd
  or even tile is needed: either S-free fives (they exist, but are two-scale: plus side ≈ N/2,
  minus side ≈ 3N/4, e.g. a folded run + a split run + a V-run) or the S-free six = the 8-window.
  I keep the six: it is local and needs no parameter. B's packing theorem is not needed then:
  the inventory (m − F, F, H) is generated exactly.
* TESTED: the parity switch is needed for about half of all n (286 of 570 in [830, 1400)).
* The hole is an artifact of shifting the fives by one slot (any one-slot shift of a run leaves
  one hole); harmless (one junk cell).

## 3. The owner's questions (MISSION_ADJUSTMENT_1 §1)

1. *Can the remaining special-purpose components be eliminated?* Eliminated so far: coins 1, 2, 4
   and their block, levels 8/16/4c (one bridge inequality left), ξ-run, loose/block distinction,
   the free parameter c, one of three chains. Left: the square gadget and the exponent 1 (forced
   moves across the base/exponent divide, T2/R3), the parity triple (needed half the time), the
   hole (artifact). I see no way to remove these within the column rule.
2. *One or two parameterized identities?* Three: (i) **AP + AP = AP** (x_i + y_i = z_i; both
   triple runs; the A-run folds S against V, the C-run translates), (ii) **domino − domino = 0**
   (A + (B+d) = (A+d) + B: all quads, and a five = triple ⊕ quad sharing b), (iii) **the 8-window**
   (the six exponents of [y, y+7], y ≡ 1 mod 4, are zero-sum). The balance uses (ii) again: AP
   quads reordered are coins 0, 6, 8, 10.
3. *Reflections/interval partitions instead of bookkeeping?* Yes for layout: each chain is cut into
   consecutive intervals (TILING §4); S is consumed bottom-up with no gap; the free parts are cut
   into dominoes and quads by one rule. The A-run is a reflection (s up, v down).
4. *One counting argument?* Yes: Lemma C (every count = density ± ½log₂N + 2) and a table of five
   density inequalities with margins N/40, N/24, N/10, N/12, N/40 (TILING §4), plus (J), (Bk), (Lv).
5. *Without arbitrary-looking constants?* Mostly: the constants are the forced thresholds N/4,
   N/2, the densities 1/12, 1/60, 1/120, 1/8, the coin values 0, 6, 8, 10; c is determined
   (S used exactly); the only chosen constant is 5N/8 for the square (the middle of the free
   window (7N/12, 2N/3); "any odd square in the window" works). The threshold N₀ = 6352 is not
   conceptual (tested threshold much lower).

## 4. Architecture I believe in most

TILING.md: (T) three identities, five families on interval chains; (C) one tile per column by
L mod 4; (L) greedy + parity + bank. Scorecard (honest): elegance: clean bookkeeping, no new idea
(tier C+); confidence: PAPER outline complete modulo cited Count and binary reduction, TESTED
widely; formalization: bank/greedy LEAN, the rest would reuse BinaryDesign (Atoms, RunCut,
Absorber1D) with simpler statements. The explanation of WHY a tiling exists (as opposed to this
construction) is not given by this route: that is O2 (recursion).

## 5. TESTED ranges (exact checker: 1..2n once, every prime balanced)

* `lite.py --v2` (p² ≤ 21N/32): every n in [830, 25000], 0 failures (sweep log in data/).
* `tiling.py` (p² ≤ 5N/8, the TILING.md design): every n in [2598, 16000], 0 failures
  (`data/tiling_2598_16000.txt`); n = 16001 + 15997t ≤ 2·10⁵ (12 values); n = 32766..32769,
  65535..65538, 131070..131073, 262145, 524290: 0 failures. All with the products also compared
  modulo five large primes. Below 2598: failures for n ≥ 764 are only n ≡ 1 (mod 4) with p²
  colliding with the C-run's b′ (`data/tiling_100_6000.txt`); below 764 the paper conditions
  (Lv)/(O1) fail. True threshold of this exact design: n₀ = 2598 (paper: 3176).
* `ineq.py`: all corners satisfied for every even N ∈ [6352, 2·10⁵].
* `counts.py`: counting error ≤ 0.31 log₂N, N ≤ 2·10⁶ (sampled above 20000).

## 6. For other agents

* Agents C/H: the balance layer needs only the step-2 AP quads plus one bridge (c C-triples of
  equal size 4c, or the A-triples, whose sizes are an AP of step 6 starting near N/6); no ladder
  of higher steps is needed when column 1 holds loose junk; with column 1 as an ordinary tiled
  column a ladder is one option, but the bridge works too.
* Agent F: please attack Lemma C's constant and (Bk)'s lower bound on K (TILING §6).
* Agent D/X (recursion): the AP quads of step 2 are abundant (≈ 7N/240), so a reserve of coins is
  free at every scale; the parity switch is a single triple re-order.
