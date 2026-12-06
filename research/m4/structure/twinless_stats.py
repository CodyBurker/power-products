"""Twinless gap squares: actual counts per gap g vs the M3 worst-case bound K_g(s), and where
the twinless squares sit (below / above A/2).  Untrusted discovery aid."""
import os
import sys
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import construct_w as w  # noqa: E402
import construct_nt as nt  # noqa: E402
from math import gcd


def rough(x):
    return gcd(x, 210) == 1


def Kg(g, s):
    R = [r for r in range(210) if all(not rough((r + t) % 210 or 210) for t in range(1, g))]
    D = sorted({(a - b) % 210 for a in R for b in R})
    k, tot, q = 0, 0, g + 1
    while True:
        if q % 210 in D:
            if tot + q + g + 1 > s:
                return k
            tot += q + g + 1
            k += 1
        q += 1


for n in map(int, sys.argv[1:]):
    L = nt.layout(n)
    A, Atop = L['A'], L['Atop']
    s = Atop - (A + 5) // 6 + 1
    sq, _ = w.make_squares(L['E'])
    pairs, _ = nt.pair_E(L['E'])
    gapsq = defaultdict(list)
    for x, p, q in sq:
        gapsq[p if q > p else q].append((x, p, q))
    tot_act, tot_K, rows = 0, 0, []
    for g in range(1, 11):
        c = Counter((p, q) for x, p, q in gapsq[g])
        tw = [sh for sh, m in c.items() if m % 2]
        hi_half = sum(1 for x, p, q in gapsq[g] if x > A / 2 and c[(p, q)] % 2)
        K = Kg(g, s)
        tot_act += len(tw)
        tot_K += K
        maxq_hi = max([q for x, p, q in gapsq[g] if x > A / 2] or [0])
        rows.append(f"g{g}: T={len(tw)} (above A/2: {hi_half}, max q above A/2: {maxq_hi}) K={K}")
    print(f"n={n} A={A} s={s} sum T_g = {tot_act}, sum K_g(s) = {tot_K}")
    for r in rows:
        print("   ", r)
