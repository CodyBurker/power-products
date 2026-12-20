# ELEGANCE SCORECARD (MISSION §3)

Tiers: S generative principle; A conceptually unified; B elegant construction; C beautiful
insight with technical machinery; D technical solution. Target: A, stretch S.
Weights: conceptual simplicity 25, natural motivation 20, uniformity 15, visual
interpretability 15, exceptional cases 10, independence from computation 10, generality 5.
Correctness is a separate prerequisite; keep elegance, confidence and formalization apart.

| Candidate | Tier | Weighted score | Correctness confidence | Formalization | Scored by |
|---|---|---|---|---|---|
| W1 (master) | D | not scored | LEAN, all n ≥ 3 | complete | – |
| Design L (binary, explicit; paper/ on exp/binary-final) | C | not scored yet (Agent H) | LEAN for n ≥ 4096; n ≤ 4095 by certificates | complete (n ≥ 4096) | – |
| Design L (same), Agent H's audit | C | 45/100 | as above | as above | H (round 1) |
| Frame + explicit tiling ("L-lite in the frame", O1) | open (target B/A) | – | frame PAPER; packing PAPER+TESTED; ladder PAPER sketch; tiling CONJECTURE (L-lite v1 TESTED n ∈ [1914, 4200]) | none | – |
| Frame + explicit Tiling v3 (g/TILING3.md; primary target since adjustment 2) | B now (H: ≈ 61 for the explicit tiling); A needs closure as a 3-line lemma, one forced move per special class, no fallback search | to be re-scored after M3 | families, packing, balance PAPER (N ≥ 6352); closure TESTED + sketch (OPEN obligation); Theorem G3 TESTED n ∈ [262, 3000] and partially above | Bank.lean (balance core) LEAN; frame theorem in progress (LN) | orchestrator (provisional) |
| Frame + recursive tiling (doubling, O2) | open (target A/S; H's estimate 75–80 if tears and the +2 step get fixed gadgets) | – | Φ, inventory, torque PAPER+TESTED; packing under doubling PAPER (A, B); arithmetic interface OPEN | Split.lean only | – |

Per-criterion scores are added when Agent H reviews a candidate (three explanations, storyboard,
and a challenge of any lemma that hides the difficulty).

Scoring rules added by the owner (adjustment 2 §7): a candidate is scored only together with its
acceptance test (five sentences, one page, worked example, gap list, storyboard, every exceptional
rule accounted for), and "a complicated proof must not receive a high elegance score merely
because its complexity has been hidden behind named lemmas": the score counts every case table,
every residue rule and every fallback as a visible cost.
Recursive candidate after review R and Agent X (2026-12-20): Tier B as a proof (≈ 66 as a target),
not closed (terminal runway D5, triple deficit 514 → 1028, no base window); kept as explanation.

## Adjustment 6 review (opened 2026-12-20 ≈ 04:50 UTC) — in progress

Baseline for measuring improvement (owner): the discovery path of Free Sixes has **23 moves,
16 choices, 5 constants, 9 exceptions, 12 pieces of hidden work** (three-slide: 23 / 18 / 7 / 10 /
12; N, `n/data/path_tally.md`, exp/beauty-n c26dc6c). Verified versions: three-slide
(exp/slide-lean 1d9d65b), Free Sixes (exp/free6-lean 2307610); verified example n = 39 for both
(exp/example-lean 8814d8d).

Every candidate is entered here with: concepts eliminated / introduced; exceptions eliminated /
introduced; independent choices; hidden bookkeeping; capacity inequalities (number, nature);
dependence on certificates; smallest faithful example; visual advantages; Lean status; where
complexity moved; tally (moves / choices / constants / exceptions / hidden).

| Candidate | Source | Status | Tally | Verdict |
|---|---|---|---|---|
| Free Sixes | LF, N | LEAN | 23 / 16 / 5 / 9 / 12 | baseline |
| Three-slide | G, CL, LA, LN, LC | LEAN | 23 / 18 / 7 / 10 / 12 | verified fallback |
| Single-slide (SS) | DS | TESTED (every n ∈ [2001, 12000], samples to 300000; fails below 870) | — | active candidate |
| Paired fives | owner | local identity: paper check only | — | B evaluates after its independent pass |
| Coin grid (tiles in fours, + − − +) | orchestrator | CAND, identities TESTED | — | K investigates |

Checkpoints: S1 ≈ 09:00 UTC, S2 ≈ 15:00 UTC (reasons to continue or stop are recorded here).
