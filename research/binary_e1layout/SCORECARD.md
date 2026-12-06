# SCORECARD — E1L (closed-form transcription of E1's binary design)

Candidate: PIECES.md — three deterministic families (T1, T2, F), two coin squares, seven runs
cut into quads/sixes by fixed blocks, strays and surplus quads to column 1, square gadget for
n ≡ 1 (mod 4). Status: TESTED for every n in [4096, 4400] (+ logs); no PAPER/LEAN yet.

- Essential ideas: garbage column; 3 affine families; runs → domino blocks; one counting identity.
- Exceptional cases: n ≡ 1 (gadget, one T1 triple removed), n ≡ 2 (exponent 1 is junk).
- Constants: |W| ≤ 12 (needs colLen n 1 ≥ 13 + z, i.e. N ≥ 8192); ≤ 3 surplus quads.
- Hard part: the counting identity (enough quads ⇔ junk fits), PIECES.md §6.

Dead ends: single-w bank with w = 2h (too few fours); 4-chunks as coin 4 (LOG.md).
