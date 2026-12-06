"""Linear-regime crossovers (A beyond the grid).
(a)  gc >= (8A/35) sum_T 1/v - (61/35)|T|,  need 1045 A <= 1000 (8 gc - 16)
(bc) 4 gcount <= A - sum_S [(8A/35)(1/s - 1/m) - 114/35],  gcount = gc - coreT >= ..., need
     (b) 100 (2*4gcount + 16) <= 106 A    (hi = 8 gcount + 4 coreT <= 8 gcount + 16)
     (c) 1899 (13 + 4 gcount) <= 1000 A
T = fixed tops + first K T0 tops; S = nontops sorted by 1/s - 1/m, best k."""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import smooth_upto, top_of, TILES, val
SM = smooth_upto(10 ** 7)
FIXED = sorted(val(t[3]) for t in TILES)
T0 = [x for x in SM if top_of(x) == x and x not in FIXED]
NT = sorted(((s, top_of(s)) for s in SM if top_of(s) != s), key=lambda p: -(Fr(1, p[0]) - Fr(1, p[1])))
for K in (60, 80, 100, 120, 149):
    T = FIXED + T0[:K]
    sl = Fr(64, 35) * sum(Fr(1, v) for v in T) - Fr(1045, 1000)
    print('a: K', K, 'crossover', float((Fr(8 * 61, 35) * len(T) + 16) / sl))
pre = [Fr(0)]
for s, m in NT:
    pre.append(pre[-1] + Fr(1, s) - Fr(1, m))
for k in (100, 150, 200, 250, 300, 350, 400, 500):
    u = 1 - Fr(8, 35) * pre[k]        # 4 gcount <= u A + 114k/35
    e = Fr(114 * k, 35)
    # (c): 1899 (13 + uA + e) <= 1000 A
    cc = 1899 * (13 + e) / (1000 - 1899 * u)
    bb = (100 * (2 * e + 16)) / (106 - 200 * u)
    print('S size', k, 'slope 4G/A', float(u), 'c crossover', float(cc) if 1000 > 1899 * u else None,
          'b crossover', float(bb), 'max s', max(p[0] for p in NT[:k]))
