#!/usr/bin/env python3
"""Summarise a sweep file: per class n mod 8, the sets of h, t, hole, window, switch, failures."""
import sys
from collections import defaultdict
tab = defaultdict(lambda: defaultdict(set)); fails = []; ok = 0; minK = None; mingm = None; ns = []
for fn in sys.argv[1:]:
    for line in open(fn):
        w = line.split()
        if not w or w[0].startswith('#'):
            continue
        n, r = int(w[0]), int(w[1]); ns.append(n)
        if w[2] != 'OK':
            fails.append((n, ' '.join(w[3:]))); continue
        ok += 1
        f = dict(x.split('=') for x in w[3:])
        for k in ('h', 't', 'hole', 'window', 'switch'):
            tab[r][k].add(int(f[k]))
        K, gm = int(f['K']), int(f['gmargin'])
        if n >= 5398:
            minK = min(minK or K, K); mingm = min(mingm or gm, gm)
print(f"lines {len(ns)}  range [{min(ns)}, {max(ns)}]  OK {ok}  FAIL {len(fails)}")
for r in range(8):
    print(r, {k: sorted(v) for k, v in tab[r].items()})
print("min K (n>=5398):", minK, " min greedy margin (n>=5398):", mingm)
print("failures:", fails[:40], '...' if len(fails) > 40 else '')
if fails:
    print("largest failing n:", max(n for n, _ in fails))
