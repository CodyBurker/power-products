* Sweep `leN2 --r1odd` (p = largest odd with p² ≤ n; h makes R1 odd; NO fallback), every
  n ≡ 1 (mod 4) in [265, 20000]: 4934 built, 14 failures, all n ≤ 437, all "p² not free" (the
  square lies below R1). TESTED: 0 failures for n ≡ 1 (mod 4) in [441, 20000].
  (`data/sweep_leN2_r1odd.txt`, `data/fails_leN2_r1odd.txt`.)
* Sweeps near58 (18 fails ≤ 629), leN2 head-h (1239, n ≡ 5 mod 16), le58 (180, window ≤ 2597).
  topN sweeps aborted (time). classify.py: v3.0 run parities are functions of n mod 16.
* G moved to v3.1 (c6ad912, square in Q1 ≤ 3N/4). Derived Q1 formulas, window.py check to 5·10⁷.
* Lemma SQ written (SQUARE.md). Orchestrator wrap-up: stopped; allsq31/big31/sweep_bb not run.
