# Agent F log (structural impossibility, adversarial testing) — branch exp/beauty-f

## 2026-12-19 — foundations
Read RULES, MISSION §1–5, §11, STATE, E4 LOG (S1–S3), results.md (R1–R8, N1–N3).
Wrote foundations.py / foundations2.py / foundations3.py and FOUNDATIONS.md: R1, S1 (with an exact
boundary table for N mod 8 and for 2N+2), S2 (exact count σ(a,b), type conservation), S3/H1
(true for every N and every L), the odd transition (changes no column), H2, H3 (corrected:
flexibility from L = 6; size 5 necessary, ≥ 6 never necessary), H4 (placement assumption P;
co-oriented children preserve balance exactly), R3 (holds for all solutions in a weaker form).
All confirmed; no claim refuted; H3 corrected in detail.

## 2026-12-19 — round 1 of the impossibility program
THEOREMS.md T1–T7 (PAPER): base set forced under Z (exponent threshold is not a choice; density
1/2 is the arithmetic of the 3-term identity); n ≡ 1 mod 4 needs |U| ≥ 2 unbalanced odd columns in
ANY solution, and |U| = 2 forces powers of one m (square gadget = minimal); sizes 3,4,5 necessary
and sufficient; length-3 columns never self-balanced, |D| ≥ 4 with equality exactly the R4 shapes;
column 1 is the forced parity absorber; N1 corrected (false for size 5); local doubling
corrections need a reserve at lengths 3,4,5,6,8.
negs1.py (tables), selfbal.py (CP-SAT: columns of length ≥ 4 and column 1 with D = 0, length-3
columns summing to 0): strong model OPTIMAL at N = 22, 30, 32, 38, 40; INFEASIBLE at 14, 16, 24;
UNKNOWN (90 s) at 46 — model too slow, being improved.

## 2026-12-19 — local 2-adic balance; T8 (R4 everywhere fails exactly at N ≡ 4, 6, 12, 20 mod 32)
selfbal2.py (one int per cell + AllDifferent; much faster). With --r4 (every length-3 column
D = ±4, every column of length ≥ 4 D = 0, column 1 |D| ≤ 4): OPTIMAL for all N ≡ 0, 6 (mod 8) in
[16, 144] except INFEASIBLE at 14, 38, 70, 102, 134 (= 6 mod 32). Explained by T8: the R4 shape for all
length-3 columns is a perfect matching of two paths of odd length when N ≡ 6 mod 32
(r4match.py: fails exactly for N mod 32 ∈ {4, 6, 12, 20}, N ≤ 3000). Without forcing R4 (strong
model: L ≥ 4 and column 1 self-balanced, length-3 columns summing to 0) N = 38 is OPTIMAL.
Example structure: universal self-balanced 4-tile (x, −(x−4), −(x+8), x+4) appears spontaneously.

## 2026-12-20 — T9, T10, adversarial checks of B and D
T9 (small-exponent budget: why 6/7-groups), T10 (local balance TESTED to N = 174 incl. strong variant
at N ≡ 6 mod 32: 38, 70, 102, 134 OPTIMAL; split doubles gaps). Verified D's frontier theorem
(M < 2^14, all i) and B's packing Theorem 2 on random multisets (check_b_packing.py, 468 728 cases,
0 mismatches). SUMMARY.md written.

## 2026-12-20 — T11: all-self-cancelling designs are impossible (even-exponent budget)
shadows.py re-derives C's C2 table (sizes 3–5 agree; sizes 6–8 counted). shadows2.py: min evens of an
SC tile of size s ≤ 8 is (−s) mod 4 (fails at s = 9: one even can be SC). sc_budget.py: if every
length-5 and single-6-group length-6 column is SC, evens needed ≈ N/8 + N/192 > N/8 available; deficit
for every Z-exact N ≥ 496 (≤ 40000) and on paper for N > 2115. Forward to Agent C.

## 2026-12-20 — round 2 (orchestrator brief): frame attack, forcedness, generations
ROUND2.md: frame lemma correct for n ≡ 0, 3; NEG A2 (n ≡ 6 mod 8: "1 inside a tile" impossible by
parity), NEG A3 (square column height 4/5 for 34 N ≤ 346; fix with 3/4/5-cell piece), A4 (special
piece not placement-independent); frame.py exact CP-SAT sweep N ≤ 160; AP quad values and "quad =
smallest coin" (B1, B2); forcedness chain C1–C11; generation compatibility D1–D2 (gen.py: arithmetic
radius 1–2 tiles in 13 transitions; packing forces 4–5 re-tilings at N ≤ 48); D3 G's tiling re-checked.
