# Agent CL (closure) — SUMMARY (2026-12-20)

Branch `exp/beauty-cl`, directory `research/beautiful/cl/`. Files: `CLOSURE.md` (theory, design
rule, evidence, pictures, exceptional rules), `PARITY.md` (F₂ system, slide graph, general
closure theorem; adjustment 3 §2–§4), `closure.py` (full construction, search-free closure,
exact check), `parity.py` (closed formulas, obligations to 10⁷), `tilegroup.py`, `sqscan.py`,
`data/` (with `data/README.md`: one record per computation), `LOG.md`.
`g_tiling3.py`, `lite.py`: verbatim copies of G's v3.0 code (packing, balance, checker).

## 1. Strongest results

| result | label | where |
|---|---|---|
| **Design rule (T4).** In the v3.0 layout three one-step slides — (h) c ≡ ε (mod 2), (t) six block starts at y₀ ≡ b_low (mod 4), (top) the sink takes the odd tops (z = N − 1, z = top of W, or the triple {1, N−2 ‖ N−1}) — make every free run even for every n; the square is a hole in R1 (p² = largest odd square ≤ N/2), its neighbours a difference-4 pair. No repair quad, no search, no residue table. | parities PAPER (complete, CLOSURE §4.2; structural proof PARITY §2); positions PAPER for N ≥ 2000 given G's Lemma C3, TESTED exactly n ≤ 10⁷ | CLOSURE §4, PARITY |
| End to end: every n ∈ [262, 20000] built and exactly checked with zero closure search; 1 failure (n = 265, no odd square in a free run). Samples to n ≈ 10⁶. | TESTED | CLOSURE §6, data/ |
| **Parity = F₂ on a graph.** Path R1 —(h)— R3 —(t)— R2, pendant edges R4 —(θ)— cell 1 —(ζ)— W; three conservation laws, each a one-line count: (L1) \|R1\|+\|R2\|+\|R3\| ≡ ε, (L2) \|R4\| ≡ \|O\|, (L3) free V ≡ \|V\| + m′ + ε; unique solution "clear the leaves, give the odd tops to the cell 1". The four behaviours of the cell 1 are the four values of (\|R4\|, free V) mod 2. | PAPER | PARITY §1–§3 |
| **Tiling group (T2).** Z^U/⟨quads⟩ ≅ Z/4 ⊕ Z/2 for U = O ∪ V, by (\|X\| mod 4, \|X ∩ O\| mod 2); for one chain, by (\|X\| mod 4, #{x ≡ 1 mod 4}). Type law: #(quads o + o′ = v + v′) ≡ #{x ∈ X∩O, x ≡ 1 mod 4}; hence the window quad is forced when the number of O-dominoes is odd (a function of n mod 16). | PAPER; TESTED every even N ∈ [22, 120] | CLOSURE §2 |
| **Closure of even unions (T3 = part C of the general theorem).** Dominoes + hole pairs + one window quad ⇒ f pairs of difference 4 and quads. | PAPER (LN reports the core kernel-checked as `closure_pairs`/`closure_runs`) | CLOSURE §3.2, PARITY §5 |
| **T5.** The non-multiples of 4 in an interval are a disjoint union of quads iff their number is ≡ 0 (mod 4) and an even number are odd. | PAPER; TESTED brute force | CLOSURE §3.4 |
| General closure theorem as three independent parts A (graph parity) / B (slack) / C (arithmetic). | PAPER | PARITY §5 |

## 2. Obstructions / negative results

* N1 (PAPER): no congruence criterion characterises quad-tileable unions of runs: two odd runs
  of one chain at distance ≥ their total length are never tileable, whatever the congruences.
* N2 (PAPER): exact mirror symmetry of the free set is impossible; in the flush layout (G v3.1)
  the parity of P cannot be changed by any slide (long-range P-host quads are forced in
  classes 0, 2, 6); the layout feature that makes slide (h) possible is "the free run of S lies
  between the two O-blocks of the C-run".
* The slide graph is not connected and cannot be (O- and V-parity are separately conserved);
  (h) is an edge only mod 2; the square cannot sit in R4 for n ≡ 5 (mod 8) (PARITY §3, §6).
* The second level is not F₂: one bit (O-dominoes mod 2 = class in Z/4 ⊕ Z/2) needs a tile
  (window quad), not a slide.
* G's v3.0 "remaining gap" (same-class far-apart odd runs) was a missing move (the flip,
  CLOSURE §3.5), not an obstruction; superseded by the design rule.

## 3. Architecture and honest scorecard

Closure layer of Tiling v3.0 = "every free run is even" (three slides) + dominoes + hole pair +
window quad. Elegance: the closure becomes one principle with a picture (sliders; a graph with
five vertices); remaining exceptional rules are listed in CLOSURE §8 (8 lines, 1 forced by an
invariant). Mathematical confidence: parities proved by direct computation and structurally;
positions depend on Lemma C3 (G) and are checked to 10⁷. Formalisation: nothing in Lean by CL
yet (next task: `Slide/Parity.lean`); LN has the closure core.

## 4. For the other agents

* G / LA: CLOSURE §4.1 (layout table) and §4.5 (algorithm) are the reference; `parity.py`
  `design(n)` is an executable copy of the table. The square rule p² ≤ N/2 puts the hole in R1
  for every n ≥ 441 and lowers the paper threshold of layer T to N ≥ 2000 (G's (O1p) is gone).
* SQ: any odd square in R1 ∪ R2 ∪ R3 is admissible for the closure (rules of §4.3);
  squares in R4 are not (PARITY §3). n = 265 has none.
* z's parity: odd iff n mod 8 ∈ {1, 4, 7} (the class n ≡ 1 is decided: G's table said "by count").

## 5. Open / next

* Lean: Theorem 4 (parities) as `Slide/Parity.lean` on the shared branch `exp/slide-lean`.
* An exact criterion for unions with far-apart odd runs (probably no clean form).
