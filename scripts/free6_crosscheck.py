#!/usr/bin/env python3
"""Cross-check of Free6/Layout.lean against Agent N's reference builder (untrusted discovery aid).

Usage: scripts/free6_crosscheck.py N_BUILD_PY LO CNT [STEP]
  N_BUILD_PY = path of build.py from origin/exp/beauty-n:research/beautiful/n/scripts/
               (extract with `git show`).
Prints, for n = LO + STEP*i (i < CNT), one line per n in the format of
`lake env lean --run Free6/Test.lean cross LO CNT STEP` (Free6.crossLine); diff the two outputs.
build(n, free6=True) builds the solution and it is verified here exactly (1..2n once, products
equal prime by prime). The lines compare the parameters, the hole pair, the window quad and its
form, z, the number of re-cuts and the free runs; N's builder chooses the AP blocks of the sixes
and the re-cut blocks by another rule (top of R23 / top of the O chain), so the bank is not compared.
"""
import sys
import importlib.util

spec = importlib.util.spec_from_file_location("n_build", sys.argv[1])
nb = importlib.util.module_from_spec(spec)
spec.loader.exec_module(nb)
lo, cnt = int(sys.argv[2]), int(sys.argv[3])
step = int(sys.argv[4]) if len(sys.argv) > 4 else 1
for i in range(cnt):
    n = lo + step * i
    lhs, rhs, info = nb.build(n, free6=True)
    assert nb.verify(n, lhs, rhs), n
    sigma, a, eps = info['sigma'], info['a'], (1 if n % 4 == 1 else 0)
    x0 = 2 * sigma + 4 * a + 4 * eps
    form = 0
    if info['window']:
        form = 1 if info['window'][0] == (x0, x0 + 1) else 2
    ro = "[" + ", ".join(f"({lo_}, {ln})" for lo_, hi_, ln in info['free_O']) + "]"
    rv = "[" + ", ".join(f"({lo_}, {ln})" for lo_, hi_, ln in info['free_V']) + "]"
    print(f"{n} m={info['m']} F={info['F']} H={info['H']} h={info['h']} c={info['c']} a={info['a']} "
          f"x0={x0} holepair={len(info['hole_pair'])} window={form} z={info['z']} "
          f"recut={info['recut']} runsO={ro} runsV={rv}")
