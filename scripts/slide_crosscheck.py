#!/usr/bin/env python3
"""Cross-check of Slide/Layout.lean against Agent CL's reference closure.py (untrusted discovery aid).

Usage: scripts/slide_crosscheck.py CL_DIR LO CNT [STEP]
  CL_DIR = a directory holding closure.py, parity.py, g_tiling3.py, lite.py from
           origin/exp/beauty-cl:research/beautiful/cl/ (extract with `git show`).
Prints, for n = LO + STEP*i (i < CNT), one line per n in the format of
`lake env lean --run Slide/Test.lean cross LO CNT STEP` (Slide.crossLine); diff the two outputs.
closure.py builds and exactly verifies the solution (lite.check) for each n, with the square
rule 'half' (largest odd p with p*p <= n), which is the rule of Slide/Layout.lean.
"""
import sys
sys.path.insert(0, sys.argv[1])
import closure
from lite import check

lo, cnt = int(sys.argv[2]), int(sys.argv[3])
step = int(sys.argv[4]) if len(sys.argv) > 4 else 1
for i in range(cnt):
    n = lo + step * i
    f, info = closure.build1(n, {'prule': 'half'})
    assert check(n, f) == "ok", n
    RO = list(info['runsO'])
    if info['holepair']:        # closure.py records the O-runs before the hole pair {p^2-2, p^2+2} is removed
        hole = info['p'] ** 2
        RO = [(a, b - 1) if a + 2 * (b - 1) == hole - 2 else (a + 2, b - 1) if a == hole + 2 else (a, b)
              for a, b in RO]
        RO = [r for r in RO if r[1] > 0]
    ro = "[" + ", ".join(f"({a}, {b})" for a, b in RO) + "]"
    rv = "[" + ", ".join(f"({a}, {b})" for a, b in info['runsV']) + "]"
    print(f"{n} m={info['m']} F={info['F']} H={info['H']} h={info['h']} c={info['c']} a={info['a']} "
          f"x0={info['x0']} six={info['six']} holepair={info['holepair']} swap={info['swap']} "
          f"z={info['z']} runsO={ro} runsV={rv}")
