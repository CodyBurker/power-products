"""Scan of the layout size facts for small n (W1 item I4).
For each n: A, hi = 2n - j, hi - A, swap?, Atop (Lean rule: least rough k' > A/m, m = 6 (tauA) or 10
(tauB), tauB iff the Add gadget has an even number of odd cells).
Usage: scan.py n_lo n_hi  -> CSV on stdout."""
import os
import sys
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path[:0] = [os.path.join(ROOT, 'research/scratch/m3'), os.path.join(ROOT, 'research/scratch/m3/proof'),
                os.path.join(ROOT, 'scripts'), os.path.join(ROOT, 'research/scratch'),
                os.path.join(ROOT, 'research/scratch/m1')]
os.chdir(ROOT)
import explicit_construct as ec  # noqa
import square_construct as sc  # noqa
from layout_exact import gadget_count  # noqa


def lay(n):
    N = 2 * n
    cL, cR, C, top, ncore = ec.core_pairs(n)
    G = (n - ncore) // 4
    first = {tuple(tl) for tl in ec.TILES[:len(C) // 4]}
    sc.TILING[0] = 'hybrid'
    every = sorted((tk for tk in sc.base_squares(N - len(top) - 1)
                    if not (tk[1] == 1 and tuple(tk[0]) in first)), key=lambda tk: tk[0][3] * tk[1])
    bs = every[:G]
    last = bs[-1]
    A = last[0][3] * last[1]
    hi = N - len(top)
    cells = {s * k for t, k in bs for s in t}
    nodd = sum(1 for x in range(1, N + 1, 2) if x not in cells and x not in C and x not in top)
    swap = nodd % 2 == 1
    Atop = A
    if swap:
        addodd = sum(x % 2 for x in last[0]) % 2  # parity of odd cells of the Add gadget (k odd)
        m = 10 if addodd == 0 else 6
        k = A // m + 1
        while gcd(k, 210) != 1:
            k += 1
        Atop = m * k
    return dict(n=n, A=A, hi=hi, G=G, swap=swap, Atop=Atop, gc=gadget_count(A))


if __name__ == '__main__':
    lo, hi_ = int(sys.argv[1]), int(sys.argv[2])
    print('n,A,hi,himinusA,swap,Atop,Atop_le_hi,hi_eq')
    for n in range(lo, hi_ + 1):
        d = lay(n)
        t = (8 * d['gc'] - d['hi']) // 4
        print(f"{n},{d['A']},{d['hi']},{d['hi'] - d['A']},{int(d['swap'])},{d['Atop']},"
              f"{int(d['Atop'] <= d['hi'])},{int(8 * d['gc'] - d['hi'] in (8, 12, 16))}")
