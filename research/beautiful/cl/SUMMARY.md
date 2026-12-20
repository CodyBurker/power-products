# Agent CL (closure) — SUMMARY (2026-12-20, final)

Branch `exp/beauty-cl`, directory `research/beautiful/cl/`. Files: `CLOSURE.md` (theory, design
rule, evidence, pictures, exceptional rules), `PARITY.md` (F₂ system, slide graph, general
closure theorem, verdict §7), `FREE6.md` (the free-sixes variant in the closure language),
`RESPONSE_RV.md` (answer to RV's review: E1, G1–G6), `closure.py` (full construction,
search-free closure, exact check), `parity.py` (closed formulas, obligations to 10⁷),
`free6.py` (closed formulas of the free-sixes variant, cross-check with N's builder),
`tilegroup.py`, `sqscan.py`, `data/` (with `data/README.md`: one record per computation),
`LOG.md`. `g_tiling3.py`, `lite.py`: verbatim copies of G's v3.0 code (packing, balance,
checker). `lean/Slide/Parity.lean`: an **unverified** Lean draft (see §3).

**Nothing in this directory is LEAN by CL's own check.** Where LEAN is written below it is the
report of the agent named (LN), on `exp/slide-lean`.

## 1. Strongest results

| result | label | where |
|---|---|---|
| **Design rule (T4).** In the slide layout three one-step slides — (h) c ≡ ε (mod 2), (t) six block starts at y₀ ≡ b_low (mod 4), (top) the sink takes the odd tops — make every free run even for every n; the square is a hole in R1 (p² = largest odd square ≤ N/2), its neighbours a difference-4 pair. No repair quad, no search, no residue table. | parities PAPER (CLOSURE §4.2; structural proof PARITY §2); LEAN by LN's report (`parity_obl`, exp/slide-lean 4a379d5, for n ≥ 4096 given `PositionSpec`); positions PAPER for N ≥ 2584 (RV's bound) given Lemma C3, TESTED n ≤ 10⁷ | CLOSURE §4, PARITY |
| **Count mod 4.** \|X\| ≡ 2F (mod 4), equivalently the board congruence 3m + 2F + 2H + 1 + 2ε ≡ n + ι (mod 4); gives the parity of m and "pairs ≡ F". (This closes RV's gap G2.) | PAPER (two proofs, hand-checked in the 8 classes); LEAN by LN's report (`quads_par`) | CLOSURE §4.2 step 7 |
| End to end: every n ∈ [262, 20000] built and exactly checked with zero closure search (19739 values); 1 failure (n = 265, no odd square in a free run). 131 samples in nine ranges up to n = 1000015: 0 failures. | TESTED | CLOSURE §6, data/ |
| **Parity = F₂ on a graph.** Path R1 —(h)— R3 —(t)— R2, pendant edges to the cell 1; three conservation laws, each a one-line count. | PAPER | PARITY §1–§3 |
| **Tiling group (T2).** Z^U/⟨quads⟩ ≅ Z/4 ⊕ Z/2; type law: #(quads o + o′ = v + v′) ≡ #{x ∈ X∩O, x ≡ 1 mod 4}; the window quad is forced iff the number of O-dominoes is odd (a function of n mod 16). | PAPER for the infinite chains U (group and type law); for the finite exponent set E(N) the group is TESTED only (every even N ∈ [22, 120]) | CLOSURE §2 |
| **Closure of even unions (T3, corrected after RV's E1).** (a) o even and ≥ max(0, (f − v − \|P\|)/2) disjoint blocks ⇒ f pairs of difference 4 and quads; (b) o odd: window quad at a V-domino {w, w + 4} with w − 1 … w + 5 in one run, and ≥ max(0, (f − v + 1 − \|P\|)/2) blocks *outside the window*. | PAPER; (a) LEAN by LN's report (`closure_runs`) | CLOSURE §3.2, PARITY §5 |
| **Free sixes (N's P1) in closure language.** Same h, c, a, x₀, b_low, window, re-cuts; R2 ∪ R3 → R23 with \|R23\| = σ − 1 − 3c − ε − 2h − 2ι; slides (h), (top) remain; \|X\| ≡ 2(F + H) (mod 4); window iff o odd (same n mod 16); "pairs ≡ F" becomes v′ + \|P\| ≡ F + H; the bit t survives as the form of the window quad. Margins numerically identical to the selected design. Six = one pair of difference 4 against *any* two O-dominoes. | PAPER (parities, count); TESTED (margins every n ∈ [4096, 10⁶]; closed forms against N's builder, n ∈ [438, 1500]); nothing LEAN | FREE6.md |
| **T5.** The non-multiples of 4 in an interval are a disjoint union of quads iff their number is ≡ 0 (mod 4) and an even number are odd. | PAPER; TESTED brute force | CLOSURE §3.4 |

## 2. Refuted / obstructions / negative results

* **REFUTED: the first version of Theorem 3(b)** (blocks counted anywhere, (f − v − \|P\|)/2 of
  them). RV's counterexample X = {13, …, 23 odd} ∪ {18, 22}, f = 2. Corrected in CLOSURE §3.2.
* N1 (PAPER): no congruence criterion characterises quad-tileable unions of runs.
* N2 (PAPER): exact mirror symmetry of the free set is impossible; in the flush layout the
  parity of P cannot be changed by any slide.
* The slide graph is not connected and cannot be; the square cannot sit in R4 for n ≡ 5 (mod 8).
* The second level is not F₂: one bit (O-dominoes mod 2) needs a tile (window quad), not a slide.
* Square rule "nearest 5N/8" (G's): 18 failures in [262, 3000], all n ≡ 1 (mod 4), last 629
  (TESTED). n = 265 has no admissible odd square at all.
* Balance: the v3.0 balance argument does not transfer verbatim (κ = b′ − s′ = 4(c + h + ι)
  ≈ N/6, RV); CLOSURE §4.4 says so and points to LA's `BalanceSpec`. OPEN on paper for free sixes.

## 3. Lean status (honest)

* `cl/lean/Slide/Parity.lean` (written against LA's Layout/Spec before the coordinator gave
  `Slide/Parity.lean` to LN): **NOT kernel-checked** — the first compile was inconclusive, the
  re-run was killed (exit 137). Not bisected. Superseded by LN's file; nothing in it is LEAN.
* The harness refused writes and git in the shared worktree `slide-lean`; I only read it.
* LA's `Slide/Layout.lean` agrees with CLOSURE §4.1 item by item (h, c, a, x₀, b_low, t, y₀,
  families, runs, hole, window forms, z, e); checked by reading, no discrepancy.

## 4. Verdicts asked for

* **F₂ / graph language** (PARITY §7): for the proof of the fixed design it adds complexity
  (LN's kernel-checked proof is 148 lines of linear arithmetic with no graph; the graph gives
  no mod-4 bit). For design and explanation it helps (three laws instead of two residue tables;
  it predicted the free-sixes contraction and N2). The "general closure theorem" is packaging;
  only part C has content. Recommendation: picture + three laws in the manuscript, plain
  arithmetic in Lean.
* **Free sixes** (FREE6 §0, §5): strictly fewer objects (I3, y₀, slide (t), one run, two
  blocks), no margin shrinks, no coin lost, \|D\| = w − 2 (same size as before). Costs: the
  sixes become outputs of the closure (proof order), the window quad sits inside a run, the
  balance must be re-proved. Replaces nothing until kernel-checked.

## 5. Open

* Paper proof of balance for the free-sixes variant; Lean version of the variant (FREE6 §7
  lists the changes to Layout / Position / Parity).
* Finite Theorem 2 (tiling group for intervals) has no paper proof for general N (TESTED only).
* An exact criterion for unions with far-apart odd runs (probably no clean form).
