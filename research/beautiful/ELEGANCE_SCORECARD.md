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
| Frame + recursive tiling (doubling, O2) | open (target A/S; H's estimate 75–80 if tears and the +2 step get fixed gadgets) | – | Φ, inventory, torque PAPER+TESTED; packing under doubling PAPER (A, B); arithmetic interface OPEN | Split.lean only | – |

Per-criterion scores are added when Agent H reviews a candidate (three explanations, storyboard,
and a challenge of any lemma that hides the difficulty).
