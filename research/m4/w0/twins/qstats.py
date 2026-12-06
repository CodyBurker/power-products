"""Per-gap statistics of the W0 gap squares: counts, distinct q, twinless, where twinless sit
(untrusted discovery aid).  Usage: qstats.py n [n ...]"""
import os
import sys
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../structure'))
import construct_w as w  # noqa: E402
import construct_nt as nt  # noqa: E402

for n in map(int, sys.argv[1:]):
    L = nt.layout(n)
    A = L['A']
    sq, _ = w.make_squares(L['E'])
    by = defaultdict(list)
    for x, p, q in sq:
        g = p  # make_squares: (a1, g, d) if d > g else (a1, d, g); recover gap below
        by[(p, q)].append(x)
    pairs, _ = nt.pair_E(L['E'])
    gaps = Counter(b - a for a, b in pairs)
    print(f"n={n} A={A} G={len(sq)} pair gaps={sorted(gaps.items())}")
    shapes = Counter((p, q) for x, p, q in sq)
    tw = [(sh, m) for sh, m in shapes.items() if m % 2]
    blocks = shapes[(1, 2)]
    print(f"  blocks={blocks} distinct shapes={len(shapes)} twinless={len(tw)}")
    # twinless by min side and by q
    tl = Counter(sh[0] for sh, m in tw)
    print('  twinless by min side:', sorted(tl.items()))
    big = sorted(sh[1] for sh, m in tw)
    print('  twinless max sides:', big)
    # where: positions of twinless squares
    pos = sorted(round(min(by[sh]) / A, 2) for sh, m in tw)
    print('  twinless positions x/A:', pos)
