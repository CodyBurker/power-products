"""Direction-wise view of the global balance in the square architecture.

Total imbalance = sum over gadgets of  s1 * a * vec(v) + s2 * b * vec(u),  (a, b) = (p, q) or (q, p),
signs s1, s2 independent.  Group the terms by direction vector delta (vec(u) or vec(v) of the tile):
a sufficient condition for balance is that, for each delta, the coefficients attached to delta have a
zero signed sum (1D partition problems).  This script reports, per direction: #coefficients, #ones,
max coefficient, parity; for the q-side (small: the pair differences) and the p-side (distances).
Usage: python3 research/scratch/balance_structure.py n [greedy|hybrid]
"""
import sys
from collections import defaultdict

sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch')
import cube_construct as cc  # noqa: E402
import square_construct as sc  # noqa: E402


def gadgets(n, z=24):
    N = 2 * n
    pool = cc.smooth_upto(N)
    Z = set(pool[:z])
    G = (n - z) // 4
    lo, hi = N // 4, N
    while lo < hi:
        mid = (lo + hi) // 2
        if len(sc.base_squares(mid, Z)) >= G:
            hi = mid
        else:
            lo = mid + 1
    A = lo
    bs = sorted(sc.base_squares(A, Z), key=lambda tk: tk[0][3] * tk[1])[:G]
    cells = {s * k for t, k in bs for s in t}
    E = set(range(1, N + 1)) - cells - Z
    sq, X = sc.exponent_squares(E)
    return A, bs, sq, X


if __name__ == '__main__':
    n = int(sys.argv[1])
    if len(sys.argv) > 2:
        sc.TILING[0] = sys.argv[2]
    A, bs, sq, X = gadgets(n)
    m = min(len(bs), len(sq))
    qd, pd = defaultdict(list), defaultdict(list)
    for (t, k), (x, p, q) in zip(bs[:m], sq[:m]):
        s, b, c, d = t
        u, v = sc.sub(sc.vec(b), sc.vec(s)), sc.sub(sc.vec(c), sc.vec(s))
        qd[u].append(q)
        pd[v].append(p)
    print(f"n={n} A={A} gadgets {m}, leftover X {len(X)}, directions q-side {len(qd)}, p-side {len(pd)}")
    from collections import Counter
    print("q values overall:", sorted(Counter(q for _, _, q in sq).items()))
    ps = sorted(p for _, p, _ in sq)
    print("p quantiles:", [ps[int(f * (len(ps) - 1))] for f in (0, .25, .5, .75, .9, .99, 1)])
    for name, D in (("q", qd), ("p", pd)):
        rows = sorted(D.items(), key=lambda kv: -len(kv[1]))
        for delta, cs in rows[:8]:
            print(f"  {name}-dir {delta}: count {len(cs)}, ones {cs.count(1)}, max {max(cs)}, "
                  f"sum {sum(cs)} ({'even' if sum(cs) % 2 == 0 else 'odd'})")
        small = [len(cs) for _, cs in rows if len(cs) < 10]
        print(f"  {name}: directions with < 10 coefficients: {len(small)}")
