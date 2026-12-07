# SCORECARD — Design L (design agent B), 2026-12-07

## Best candidate: two Langford runs (`PROOF.md`, `verify.py`, `Ineq.lean`)

1. Reduction to (Z) + (D): LEAN-elsewhere (`Binary.lean`).
2. Every odd atom contains one core s + v = b (S small odd, V even, B big odd). Two affine runs:
   A {s, v | b} (S up, V down, B down) and C {s, b | v} (all up); c = ⌊N/32⌋ C-triples,
   a = m − c A-cores. A five is an A-core off by 2 plus one domino.
3. Sixes and quads are made of dominoes of consecutive elements; the free set is six named
   intervals and one hole. Column 1 takes the junk (≤ 12 < 13 cells) and the surplus quads.
4. (D): base coins 1, 2, 4; levels 8 (odd block quads), 16 (V block quads), 4c (all C-triples);
   everything else ≤ (L₁−1)N ≤ total. One C-triple is the parity switch.
5. Residues: n ≡ 2: the exponent 1 is junk; n ≡ 1: (p²)^e = p^(2e), one hole in M′.

| item | value |
|---|---|
| essential ideas | core relation in two orientations; five = shifted core + domino; dominoes; garbage column; level-chain absorber |
| families | 2 runs of cores, 1 run of sixes, 1 coin block, block quads |
| residues used | parity and mod 4 only |
| exceptional cases | n ≡ 2 (exponent 1); n ≡ 1 (square gadget) |
| constants | c = ⌊N/32⌋; six inequalities I1–I6, each valid from N ≥ 960 or lower; n₀ = 4096 |
| junk | ≤ 12 proved (PAPER), ≤ 11 observed |
| paper length | `PROOF.md` is about 3 pages including tables |

Status: TESTED for every n in [4096, 6000], around N = 2^13, 2^14, 2^16, 2^17, and 30 values up
to 10^6, including the `LayoutOK` fields of the bank's interface v4 with m = 1 and levels
(K₈, 8), (K₁₆, 16), (c′, 4c). PAPER: the whole of `PROOF.md`. LEAN: four arithmetic lemmas
(`Ineq.lean`), the ten atom lemmas (`Atoms.lean`, against copies of the bank's definitions) and
the cutting of one run into block quads and a remainder (`RunCut.lean`, also in the form of the
run definitions of `research/binary_final/DesignL.lean`).
Open in Lean: counts, chain coverage, pairing of spare dominoes, Count/surplus, filling,
completeness, existence of p (PROOF.md §8).

## Dead ends
- All L = 3 triples as {x, x+4 | 2x+4}: uses S exactly, boundary cases mod 16.
- One Langford run only: at most N/16 cores, fewer than the N/12 needed.
- Fives without a hole in B.
- Coin blocks 1, 1, 1, 4 (version 3) and 1, 2, 3: work, but do not match the bank's 1, 2, 4.
- p² ≤ 27N/32 (hole in M″) and L2's p² ≤ 5N/8: the first is not provable from the crude counts
  at N = 8192, the second lands in occupied ranges.
