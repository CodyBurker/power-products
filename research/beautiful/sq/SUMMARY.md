# Agent SQ — SUMMARY (2026-12-20)

Full report: `SQUARE.md`. Best statements:
* PAPER (Lemma SQ): with h making R1 odd, the largest odd square ≤ n lies in R1 for n ≥ 770
  (given Lemma C3 and family disjointness); m is even; p² is at an odd offset of R1 iff
  n ≡ 1 (mod 8) (then the neighbour pair {p² ± 2} is needed), even offset iff n ≡ 5 (mod 8);
  R1 ∖ p² closes locally.
* PAPER: in G's v3.1, Q1 = [N − 4m − 3, 3N/2 − 8(m + H) − 8], odd, both ends ≡ 3 (mod 4).
* TESTED: rule "p² ≤ n, R1 odd", no fallback, 0 failures for n ≡ 1 (4) in [441, 20000];
  same rule with G v3.0's h: 1225 closure failures (n ≡ 5 mod 16); the 21 bb02613 failures are
  all n ≡ 5 (mod 16) with R1 odd and were cured at head by the h-shift.
* TESTED: v3.1 square window holds for every n ≡ 1 (4) in [729, 5·10⁷] (counting).
Open: full-build samples to 500000; bb02613 + pnum 64 full sweep (scripts ready).
