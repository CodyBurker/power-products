# Agent CL — computation records (adjustment 3 §6)

Every file is the unedited standard output of the command given. "Verification" = `lite.check`
(Agent G's checker, copied verbatim): the n pairs use each of 1..2n exactly once as base or
exponent and the exponent of every prime in the two products is equal (exact integers);
`--big` adds a comparison of the two products modulo five large primes.
The closure never searches and has no fallback variant in any of these runs.

| file | command | implementation (commit of `closure.py`) | range, classes | square rule | failures | completion record |
|---|---|---|---|---|---|---|
| `closure_262_20000.txt` | `closure.py 262 20000` | e153b4d | every n in [262, 20000] (19739 values, all classes mod 8) | `auto`: largest odd square ≤ N/2, else the next larger odd squares in turn (used beyond the first candidate for 13 values n ≤ 437) | 1 (n = 265) | last lines: `range 262..20000 step 1: failures 1 (last 265) by n mod 8 {1: 1}` + case table (this run predates the `COMPLETED` line) |
| `closure_samples.txt` | `closure.py LO HI --big` for nine ranges | e85c4ec (header line of each block) | 16 (or 11, 8) consecutive n at 30000, 32760, 65530, 100000, 131065, 262140, 300000, 524285, 1000000 | `auto` (first candidate always) | **0** (131 values) | nine `COMPLETED` lines, one per range |
| `closure_prule_g.txt` | `closure.py 262 3000 --prule=g -q`, then `closure.py 262 700 --prule=g` (lists the failures) | e85c4ec | every n in [262, 3000] (2739 values) | G's rule (odd square nearest 5N/8: hole in R2) | 18, all n ≡ 1 (mod 4), all "square not free", last n = 629 | `COMPLETED: 2739 values of n, 18 failures`; second block `COMPLETED: 439 values of n, 18 failures` |
| `parity_262_10000000.txt` | `parity.py 262 10000000` | parity.py as committed with this file | every n in [262, 10⁷] | largest odd square ≤ N/2 | parities: none; positions: "square in R1" 14 times, last n = 437 | the file is the summary |
| `tilegroup_120.txt` | `tilegroup.py 120` | tilegroup.py | even N in [16, 120]; 725 intervals | — | group order 8 from N = 22; Theorem 5 criterion exact | the file is the summary |
| `free6_cross_438_1500.txt` | `free6.py 438 1500 --cross PATH` (PATH = Agent N's `n/scripts/build.py` at origin/exp/beauty-n 018225d) | free6.py as committed with this file | every n in [438, 1500] (1063 values) | largest odd square ≤ N/2 | 0 disagreements with N's `build(n, free6=True)` (m, F, H, h, c, a, free runs, hole pair, window quad and form, re-cuts, bank); 0 skipped | the file is the summary |
| `free6_4096_1000000.txt` | `free6.py 4096 1000000` | free6.py as committed with this file | every n in [4096, 10⁶] (995905 values) | largest odd square ≤ N/2 | 0 violations of the parities, the count mod 4 and the position inequalities of FREE6.md §3 (closed formulas only; `free6.py` builds nothing — the exact check of the free-sixes construction is N's sweep) | `COMPLETED: 995905 values of n, 0 violations` |
