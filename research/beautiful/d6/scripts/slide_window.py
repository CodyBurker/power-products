"""For each n: the set of generalised slides h = h0 + 2j (j in Z) for which the six linear
Position6 fields hold (Lean port, exact), i.e. the feasible window of the fold length a.
Prints, per n: h0, the feasible j-range, the corresponding a-range, and whether j = 0 (Lean)
is inside.  TESTED."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from f6 import params, layout, position6
LIN = ('c_pos', 'F_lt_a', 'r23', 'room', 'r4', 'w')

def feasible(n):
    base = params(n)
    out = []
    for j in range(-n // 8, n // 8 + 1):
        p = layout(params(n), h_delta=2 * j)
        if p.c + p.h < 0 or p.r1Len < 0:
            continue
        ok = all(v for k, v in position6(p) if k in LIN)
        if ok and p.r1Len >= (1 if p.eps else 0) and p.c + 2 * p.h + 2 * p.iota >= 0:
            out.append((j, p.a))
    return out

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    empty, notzero = [], []
    for n in range(lo, hi + 1):
        f = feasible(n)
        if not f:
            empty.append(n); continue
        js = [j for j, _ in f]
        if 0 not in js:
            notzero.append(n)
        if n % 500 == 0 or n in (100, 122, 200, 300):
            print(n, 'j in', min(js), max(js), 'a in', min(a for _, a in f), max(a for _, a in f), 'n/24, n/12, n/8 =', n // 24, n // 12, n // 8, flush=True)
    print('empty feasible window:', empty)
    print('Lean slide (j=0) outside a non-empty window:', notzero)
