# Agent G — Simplification of Design L: SUMMARY (round 1, 2026-12-19)

Branch `exp/beauty-g`, files in `research/beautiful/g/`: `LITE.md` (the design, one page + proof
obligations), `lite.py` (implementation + independent exact checker), `verify_L.py` (Design L v4
baseline, unchanged copy), `LOG.md`, `data/` (sweep outputs).

## 1. Strongest results

**R1. Design L-lite v2** (`LITE.md`; `python3 lite.py LO HI --v2`). Design L without the coin
block, without the absorber levels 8/16/4c, without the ξ-run, without the loose/block quad
distinction, with two chains instead of three and with the free parameter c replaced by
c = |S| − m − ε (so S is used exactly bottom-up: A-run, e, C-run, top c free).
TESTED: every n in [830, 7000+] (sweep to 30000 running, `data/lite_v2_830_30000.txt`), 0 failures,
with the paper conditions asserted literally (`strict`); checker = 1..2n used once and every
prime balanced (exact). Failures below 830 are all n ≡ 1 (p² collides) or n < 90.
v1 (c = ⌊N/32⌋, fives with the ξ-run, no coins): TESTED every n in [1914, 20000], 0 failures
(`data/lite_v1_1914_20000.txt`).

**R2. Coins are not needed (PAPER).** The odd block quad {x, x+6 | x+2, x+4}, ordered on four
consecutive cells, has position-independent 2-adic size 0, ±6, ±8 or ±10 (all 24 orders checked;
in general {x, x+3d | x+d, x+2d} gives 0, 3d, 4d, 5d). Lemma: K ≥ 2 such quads reach every even
t with |t| ≤ 10K (t = 10q + r; r = 2 = 8 − 6, r = 4 = 10 − 6 or 6 + 8, ...). With the greedy lemma
(process items largest first; if each d ≤ B + Σ smaller, the residual ends in [−B, B]) this is the
whole absorber: one bridge condition (c C-triples of size 4c with 4c ≤ 10K, L₁N ≤ 10K + 4c²)
and one parity switch.

**R3. Structure facts (PAPER, one-liners):**
* E = S ⊔ U, U = {x ∈ (N/2, N] : 4 ∤ x}; V = 2S is exactly U's even part; S ∪ B is one
  progression. The six is "the six exponents of an 8-window [y, y+7], y ≡ 1 (mod 4)".
* Every zero-sum triple of exponents contains exactly one element of V and at least one of S
  (types s+v=b, s+b=v, s+s′=v). The first two are s with a U-domino (v, b), |b − v| = s: the A-run (b − v = s) and the C-run (v − b = s) are one
  identity in two orientations.
* The base set is forced: a column with ≤ 2 cells cannot be zero-sum, so every x with odd part
  > N/4 must be an exponent; hence bases ⊆ {odd part ≤ N/4}, which has n + δ elements. This
  is R3 rigidity (n ≡ 1 needs a merge such as the square gadget) seen from the other side.
* A five is a triple ⊕ a quad sharing b: {s, v | b} + {b, x+2 | b+2, x} = {s, v, x+2 | b+2, x}.

## 2. Obstructions / necessity (label, assumptions)

* NEG (PAPER): one orientation holds at most ≈ N/16 triples: t A-triples need 3σ + 4(t−1) ≤ N−1;
  t C-triples need t ≤ (τ−σ+2)/4 (sum of the three runs). Assumption: distinct exponents.
  With Design L's demand rule (one triple or five per odd column) the demand is m ≈ N/12
  (m ≥ 21N/256 − 4), so **two orientations are necessary** for N ≥ 260.
* NEG-heuristic (asymptotic, A/C triples only): replacing each six by two triples raises the
  S-demand to m + 2H ≈ N/12 + N/60 = N/10, which equals the asymptotic joint A+C capacity N/10
  (sum argument). No slack; SSV triples (s + s′ = v) may add capacity (crude bound ≈ 0.1025N).
  So the S-free six is the natural fix, not an artifact. Not a theorem.
* TESTED: the parity switch is genuinely needed: total parity odd for 286 of the 570 n in
  [830, 1400). (Parity of D depends only on internal orders, not on signs.)
* Necessary atom sizes: 3, 4, 5 (columns of those lengths, PAPER); 6 only via the capacity
  heuristic above.

## 3. Architecture I believe in most

Design L-lite v2 as in LITE.md. Concept count against Design L v4:

| | Design L v4 | Lite v2 |
|---|---|---|
| atom types | 9 (A-, C-triple, five, six, block quad, loose quad, coins 1, 2, 4) | 4 (triple in 2 orientations, five, six, quad) |
| named parameters | σ, τ, m, F, H, c, a, x₀, x₁, ξ, p (+ K₈, K₁₆ levels) | σ, τ, m, F, H, a, c, x₀, p (c, a derived, no free choice) |
| chains / free runs | 3 chains, 6 runs (+1) | 2 chains, 5 runs (+1) |
| exceptional cells | 12 coin-block cells, hole, e, 2e, p², 1, switch | hole, e, 2e, p², 1, switch |
| inequalities | C1–C5, I1–I6, J, K, K′, T, Lemma 5 (≈ 17) | V, O1–O3, F, J, Bank (2), p-window (≈ 9) |
| absorber | complete sequence 1, 2, 4, 8, 16, 4c + insertion lemma | bank lemma + greedy (2 short lemmas) |
| TESTED threshold | n ≥ 4096 | n ≥ 830 |
| residue cases | n mod 4 + parity | same (n ≡ 1 square gadget, n ≡ 2 exponent 1, parity switch) |

Scorecard (honest): elegance — a clear improvement in bookkeeping, not a new idea (tier C → C+);
mathematical confidence — TESTED only, paper derivation of the chain inequalities in outline
(LITE.md, asymptotic margins N/40 or more, the p-window is the tightest: paper threshold
N ≈ 5600 with count bounds up to K₁₁); formalization — none; most of Design L's Lean
(Atoms, RunCut, Absorber1D) would carry over, plus a new 10-line bank lemma.

## 4. For the other agents

* Agents C/H (absorber): coins are unnecessary; block quads with free internal order give every
  even residual; only parity needs a switch (any A-triple: v − s odd vs 2s + v even).
* Agents B/F: S (odd numbers in (N/4, N/2]) is the scarce resource; every triple uses one; demand
  m ≈ N/12, single-orientation capacity N/16, joint ≈ N/10; V-chain condition is m + 2H + ε ≤ |S|.
* Agent E: the base set is forced (columns of length ≤ 2 are impossible), so any reformulation
  must live inside the exponent set E = S ⊔ U.

## 5. Next steps

Finish the v2 sweep and sample n up to 10⁶; write the paper derivation of O1/p-window with
explicit count bounds; try to drop the C-run's role as bridge (A-triple sizes form an AP of step 6
starting near N/6, which is ≤ 10K already); try an explicit "fives take the top 2F odd numbers".
