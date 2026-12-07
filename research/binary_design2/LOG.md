# B2 log (branch `exp/binary-design2`)

## 2026-12-06 20:30–20:50 UTC — stopped early by the coordinator (quota)

* PAPER (sketch, see DESIGN2.md): induction N → 2N is not viable (base cases N ≡ 8 mod 16, digit
  corrections need new odd cores, coin defects double).
* PAPER: odd groups need an odd number of V elements; coin triples exhaust odd ∩ (N/4, N/2].
* TESTED n = 4096..6000 (`explore1.py`): coin-triple supply minus L = 3 demand ∈ {−1, 0, 1},
  determined by N mod 32.
* PAPER: lattice normal form (blocks, V-dominoes, U3, core, charged core + difference-4 domino
  for 7-atoms); five has defect 0 on consecutive cells; parity obstruction for sixes.
* TESTED n = 4096..4130 only (`verify2.py`): (Z) 11 / 35, (D) 0 / 35. Failures: boundary triples.
* CONJ: with explicit boundary triples per N mod 32 and two special coin cores the design closes.
* Dead end: N → 2N induction with slack. Not started: SCORECARD.md, Lean.
