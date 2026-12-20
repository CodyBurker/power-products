"""C6: exhaustive enumeration of ALL solutions of the original puzzle for small n, classified by
(bases outside the frame, frame cells used as exponents, column-balanced or not).
A solution = set of n pairs (base, exponent) using 1..2n once, each pair with a side, products equal;
counted up to exchanging the two sides.  Usage: exhaust.py n
"""
import sys
from itertools import combinations
from collections import Counter

def factor(x):
    f = {}
    q = 2
    while x > 1:
        while x % q == 0:
            f[q] = f.get(q, 0) + 1
            x //= q
        q += 1
    return f

def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x

def main(n):
    N = 2 * n
    primes = [q for q in range(2, N + 1) if all(q % r for r in range(2, q))]
    fac = {x: factor(x) for x in range(1, N + 1)}
    frame = set(x for x in range(1, N + 1) if 4 * oddpart(x) <= N)
    stats = Counter()
    total = 0
    cand = [x for x in range(1, N + 1)]
    for B in combinations(cand, n):
        Bs = set(B)
        # quick necessary condition: every prime dividing a base divides >= 2 bases... (>=2 needed)
        ok = True
        for q in primes:
            if q == 2:
                continue
            k = sum(1 for b in B if b % q == 0)
            if k == 1:
                ok = False
                break
        if not ok:
            continue
        E = [x for x in range(1, N + 1) if x not in Bs]
        # order bases: by largest prime factor descending; 1 last
        order = sorted(B, key=lambda b: (-(max(fac[b]) if fac[b] else 0), b))
        # last index at which each prime occurs
        last = {}
        for i, b in enumerate(order):
            for q in fac[b]:
                last[q] = i
        closing = [[q for q in last if last[q] == i] for i in range(n)]
        bal = {q: 0 for q in primes}
        used = [False] * n
        assign = [None] * n
        sols = []
        def dfs(i):
            if i == n:
                sols.append(tuple(assign))
                return
            b = order[i]
            for j in range(n):
                if used[j]:
                    continue
                e = E[j]
                for sg in ((1,) if i == 0 else (1, -1)):
                    for q, k in fac[b].items():
                        bal[q] += sg * k * e
                    if all(bal[q] == 0 for q in closing[i]):
                        used[j] = True
                        assign[i] = (b, e, sg)
                        dfs(i + 1)
                        used[j] = False
                    for q, k in fac[b].items():
                        bal[q] -= sg * k * e
        dfs(0)
        if not sols:
            continue
        off = tuple(sorted(Bs - frame))
        fex = tuple(sorted(frame - Bs))
        for s in sols:
            # column balance: every odd m >= 3
            col = Counter()
            for b, e, sg in s:
                col[oddpart(b)] += sg * e
            cb = all(v == 0 for m, v in col.items() if m >= 3)
            unb = tuple(sorted(m for m, v in col.items() if m >= 3 and v != 0))
            stats[(off, fex, cb, unb)] += 1
            total += 1
    print(f"n = {n}: frame has {len(frame)} cells (d = {len(frame) - n}); {total} solutions (up to exchanging sides)")
    agg = Counter()
    for (off, fex, cb, unb), k in stats.items():
        agg[(cb, off, fex, unb)] += k
    for key, k in sorted(agg.items(), key=lambda kv: -kv[1])[:40]:
        cb, off, fex, unb = key
        print(f"  {k:8d}  column-balanced={cb}  bases off frame={off}  frame cells as exponents={fex}  unbalanced columns={unb}")
    print("  column-balanced solutions:", sum(k for (cb, *_), k in agg.items() if cb), " of ", total)
    print("COMPLETED", n)

if __name__ == "__main__":
    main(int(sys.argv[1]))
