* Sweep `leN2 --r1odd` (p = largest odd with p² ≤ n; h makes R1 odd; NO fallback), every
  n ≡ 1 (mod 4) in [265, 20000]: 4934 built, 14 failures, all n ≤ 437, all "p² not free" (the
  square lies below R1). TESTED: 0 failures for n ≡ 1 (mod 4) in [441, 20000].
  (`data/sweep_leN2_r1odd.txt`, `data/fails_leN2_r1odd.txt`.)
