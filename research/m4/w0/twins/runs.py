"""Block structure of E: cut maximal runs of consecutive integers of E into blocks (shape (1,2));
count leftovers per region (untrusted discovery aid).  Usage: runs.py n [lo_frac]"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from explore import nt  # noqa: E402

n = int(sys.argv[1])
lo = float(sys.argv[2]) if len(sys.argv) > 2 else 0.5
L = nt.layout(n)
A, E, hi = L['A'], sorted(L['E']), L['hi']
D = [x for x in E if x > lo * A]
runs, cur = [], [D[0]]
for x in D[1:]:
    if x == cur[-1] + 1:
        cur.append(x)
    else:
        runs.append(cur)
        cur = [x]
runs.append(cur)
left = [x for r in runs for x in r[len(r) - len(r) % 4:]]
nb = sum(len(r) // 4 for r in runs)
gl = [b - a for a, b in zip(left, left[1:])]
print(f"n={n} A={A} |D|={len(D)} runs={len(runs)} blocks={nb} ({4*nb} el.) leftovers={len(left)}")
print('  run length hist:', sorted(Counter(len(r) for r in runs).items()))
print('  leftover consecutive gaps hist:', sorted(Counter(gl).items())[:40])
