# COMPARISON — the two search-free constructions (orchestrator, 2026-12-20)

Owner's strategic adjustment 3, §1. Sources read in full: Agent G's `g/TILING3.md` (v3.1,
exp/beauty-g c6ad912) and Agent CL's `cl/CLOSURE.md` (exp/beauty-cl e153b4d). Labels as in
RULES.md. Items marked *pending* depend on computations still running when this was written;
the evidence table at the end is updated when they finish.

## 0. Decision

**Primary: CL's slide design** (the v3.0 interval layout + three one-step slides).
**Fallback, preserved and not developed further: G's v3.1** (the flush layout + residue table).
Reason in one sentence: in CL's design the closure needs only the *parities* of the free runs,
which are proved symbolically, and every closing tile is local; in v3.1 one run has a parity no
slide can change, which forces a long-range repair quad and a table of residues of run bottoms.

Both share everything outside the closure: frame, counting lemma, the three tile identities,
packing by height mod 4, balance by greedy + bank. So the choice concerns one layer (T) only.

## 1. The exact mathematical differences

| | G v3.1 ("flush") | CL ("slides") |
|---|---|---|
| order of the S-blocks | C-run s′ at the bottom of S, A-run s above it | A-run s at the bottom, C-run s′ above it |
| what defines c | "the A-run's b ends exactly at N − 1": c = (4m′ + s₀ + w₀ − N − 3)/2 | "S is used exactly": c = \|S\| − m′ − ε − h − 2ι, h ∈ {0, 1} chosen so that c ≡ ε (mod 2) |
| free O-runs | P (crossing N/2), Q1, Q2, the fives' domino | R1 (top of S, between the two O-blocks of the C-run), R2, R3, R4, the fives' domino |
| free V-run | W, over the same interval as Q1 | W, over the same interval as R3 |
| parity control | six type T by table; z in one of four runs by table; P-host quad in classes 0, 2, 6; neighbour quad for the square; 1-triple at the least b ≡ 5 (mod 8) of Q1 with b + 1 ∈ W | slides (h) one triple changes family, (t) the other form of the window identity, (top) the top exponent N − 1 is loose; z = N − 1 or the top of W |
| information the proof needs | parity AND bottom residue (mod 4, mod 8) of four runs, in 8 classes, for 2 six types | five parities, each a congruence proved in a few lines |
| long-range tiles | P-host quad u + w = y + y′ whose pairs are ≈ N/4 apart | none: every closing quad is two dominoes of one chain, or contains the hole pair, or is the window quad |
| square (n ≡ 1 mod 4) | largest odd p² ≤ 3N/4, in Q1; e = σ, 2e = 2σ (chain bottoms) | largest odd p² ≤ N/2 = n, in R1; e = σ + 2a; hole pair {p² − 2, p² + 2} when both sides are odd |
| exponent 1 (n ≡ 2 mod 8) | {1, b ‖ b + 1}, b found by a residue rule in Q1 | {1, N − 2 ‖ N − 1}: the two top exponents |
| window quad | 5-window or 7-window form, at the least admissible x of a run meeting W | at the bottom of W, form decided by t |

## 2. The owner's six questions

1. **Fewer genuinely independent ideas.** CL: (i) a quad is a centrally symmetric 4-set, so an
   even run closes by dominoes; (ii) three blocks can slide by one step; (iii) a hole's
   neighbours are a difference-4 pair; (iv) one window quad when the count mod 4 demands it
   (forced: type law). G v3.1: (i) dominoes; (ii) the residue table; (iii) z placed by table;
   (iv) P-host quad; (v) neighbour quad; (vi) the 1-triple's residue rule; (vii) window quad in
   two forms. **CL.**
2. **Fewer exceptional arithmetic conditions.** CL lists eight rules, of which four are forced
   by counting (z's chain, the 1-triple, the window quad, the square's existence). G v3.1 has the
   8-row table with a different combination of gadgets per row. **CL.**
3. **Easier to prove uniformly for arbitrary n.** CL's Theorem 4 derives all parities from the
   definitions (steps 1–6) and the positions from Lemma C3; G's gaps G1 (the table is not derived
   symbol by symbol) and G2 (no explicit N₀ for the geometric obligations, including "the P-host
   quad lands in its target at an even offset") are open. **CL**, subject to the review now
   running (agent RV).
4. **Maps most naturally into `solution_of_inventory`.** The inventory theorem takes lists of
   3-, 5-, 6- and 4-blocks plus pieces, a greedy-ordered list F and K ≥ 2 AP quads. In CL's
   design the quads are produced by one generic statement ("even runs → dominoes → quads",
   Theorem 3), which is being formalized as a reusable lemma; consecutive O-dominoes are the
   bank's AP quads, so the bank is untouched. In v3.1 the P-host quad is a class-specific block
   with a large |D| that the greedy bound must absorb. **CL.**
5. **Clearest geometric explanation.** CL: two tracks with coloured blocks, three sliders, every
   white gap of even length, a missing tooth, one window. G v3.1 has two attractive features —
   the A-run ends exactly at the last odd number, and the free run P crosses N/2 so there are
   three free O-runs instead of four — but pays for them with the table. **CL**, with G's two
   features noted for question 6.
6. **A third, simpler construction?** OPEN, with a precise obstruction (CL's N2): if the A-run is
   flush at N − 1, the parity of P is fixed by n mod 8 and no slide changes it (m′ mod 2 is
   forced, and the b′ block moves only by two places). Keeping the free S-run *between* the two
   O-blocks of the C-run is what makes slide (h) available. A hybrid would need a layout with
   fewer free runs in which every run still lies on an edge of the slide graph; whether one
   exists is part of CL's current task (the F₂/graph formulation tells exactly what a layout
   must provide: every connected component of the slide graph must have even defect).

## 3. Remaining obligations

**Primary (CL's slide design)** — to be closed in `g/PROOF.md` for n ≥ 5398:
* P1 Lemma C3 with explicit constants, including column 1 and column p (shared with v3.1).
* P2 every positional inequality of CLOSURE.md §4.4 as an explicit inequality in N (claimed
  N ≥ 2000; to be re-derived and audited at N ≥ 10796).
* P3 disjointness and exhaustive coverage written as formulas (the layout table §4.1).
* P4 balance capacity on this layout, including the tile containing the exponent 1
  ({1, N − 2 ‖ N − 1}; Agent X found such a tile outside C's bound at N = 260) and the hole pair.
* P5 independent review and re-implementation from the text (agent RV).
* P6 completed sweep with a completion record (*pending*: committed evidence so far is
  n ∈ [262, 3000] with 14 failures, all n ≤ 437, all "square below R1").

**Fallback (G v3.1)** — would remain if it were revived: G1 (derive the 8-row table), G2
(explicit N₀), the |D| bound of the P-host quad in the greedy, G3/G4 as for the primary.
G3 (frame lemma) is no longer a citation: it is LEAN (`solution_of_tiling`, exp/beauty-ln).

## 4. Evidence (computational claims, in the form required by adjustment 3 §6)

| claim | implementation @ commit | variants / fallback | range, classes | verification | failures | complete? |
|---|---|---|---|---|---|---|
| CL slide design closes | `cl/closure.py` @ e153b4d (`closure.py 262 20000`) | none; no fallback; square rule `auto` (largest odd square ≤ N/2, else the next larger odd squares in turn — used beyond the first candidate for 13 values n ≤ 437) | every n in [262, 20000] (19739 values, all classes mod 8) | `lite.check` (permutation + prime balance) | 1 (n = 265, square placement) | yes (`cl/data/closure_262_20000.txt`, final line `range 262..20000 step 1: failures 1 (last 265)`; record in `cl/data/README.md`) |
| slide design, RV's independent implementation from the text alone | `rv/rv_construct.py` @ a054825, driver `rv_sweep.py` (exp/beauty-rv d68405e) | the text's rules; no search, no fallback; every obligation checked, never repaired | every n in [262, 20000] (19739 values, all classes) | RV's own checker: permutation of 1..N, balance of every prime (own sieve), big-integer products for n ≤ 330, Σ D = 0, free set = §4.1 table | 14, all n ≤ 437, n ≡ 1 (mod 4), "p² not a free exponent"; **0 for n ≥ 438** | yes (`rv/data/rv_sweep_262_20000.txt`: `[262, 20000]: complete, 19739/19739 processed`) |
| same, adversarial and random n | same | same | 318 adversarial n in [5624, 998003] (2^k ± 3, 3·2^(k−1) ± 3, binary runs, near squares, count extremes) + 48 random n (seed 20261220) in [21693, 978966] | same | 0 | yes (`rv/data/rv_adv.txt`, `rv_random.txt`) |
| slide design, N's independent implementation | `n/scripts/build.py` @ 4d95007 (exp/beauty-n 018225d) | none | every n in [438, 8000] | N's exact check (permutation + prime-by-prime) | 0 (109 failures in [3, 437]; works from n = 39 in class 7) | yes (`n/data/sweep_438_4000.txt`, `sweep_4001_8000.txt`) |
| slide design, CL's samples | `cl/closure.py --big` | none | 131 values in nine ranges up to n = 1000015 | `lite.check` + products mod five large primes | 0 | yes (`cl/data/closure_samples.txt`) |
| slide design as fixed by `Slide/Layout.lean`, G's blueprint checker | `g/proof_check.py` @ 9ecb106 (exp/beauty-g 490a918) | formulas only; no search, no repair; every numbered statement of `g/PROOF.md` asserted | every n in [4096, 30000] (25905 values); every n in [2048, 4095]; 138 samples up to 10^6 | exact end-to-end check | 0 | yes (`g/data/proof_check_layout_4096_30000.txt`, `…_2048_4095.txt`, `…_samples.txt`) |
| free-sixes variant (compression candidate) | `n/scripts/build.py --free6` @ 4d95007 | none | N: every n in [438, 8000]; orchestrator: every n in [8001, 20000] + 16 consecutive n at 30000, 32760, 65530, 100000, 131065, 262140, 300000, 524285 | N's exact check (permutation + prime-by-prime) | 0 | yes: `data/free6_8001_14000.txt`, `data/free6_14001_20000.txt` (`6000 ok, 0 failures` each), `data/free6_samples.txt` (the ninth sample block, n = 10^6, was killed by the memory limit and is NOT a result) |
| free-sixes variant: parities, count mod 4, position inequalities only (builds nothing) | `cl/free6.py 4096 1000000` (exp/beauty-cl cbf5176) | — | every n in [4096, 10^6] (995905 values) | formula check | 0 violations | yes (CL's report) |
| G v3.1 closes | `g/tiling3.py` @ c6ad912 | none exist in v3.1 | every n in [3001, 20000] (G, commit 3655967: sweep completed, premature claim corrected) | `lite.check` | 0 | yes (G's computation records on exp/beauty-g) |
| G v3.1 closes (orchestrator's re-run) | `g/tiling3.py` @ c6ad912, driver `data/orch_sweep.py` and verifier by the orchestrator | none | every n in [726, 20000] (19275 values) | own verifier: permutation of 1..2n + balance of every prime (own sieve) | **0** | **yes**: `data/orch_v31_726_10000.txt` (`COMPLETE range 726..10000: 9275 values, failures 0`), `data/orch_v31_10001_20000.txt` (`COMPLETE range 10001..20000: 10000 values, failures 0`) |
| v3.0 with search | `g/tiling3_search.py` | search menu + variants | [262, 20000] | `lite.check` | 0 (G's claim) | historical; superseded |

A finite sweep is evidence for the absence of implementation errors and for small-n thresholds;
it is never used in place of the general argument.
