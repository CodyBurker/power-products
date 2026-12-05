"""R1: how good is a Lemma-N-type LOWER bound on #squares with max(p, q) <= t, for small t?
LB(t) = G - [class lower pairs that may have span > t (nbig2 'small' + 'bigd' + 'last' at X = t)
             + #rough squares (all have max >= 210 > t) + partner + T + hole squares].
Compared with the real count in the construction.  Usage: python smallsq.py n ..."""
import sys
from collections import Counter
sys.path.insert(0, 'research/scratch/r1')
sys.path.insert(0, 'research/scratch')
import sqdist as sd             # noqa: E402
import explicit_construct as ec  # noqa: E402
import capacity_check as cc     # noqa: E402
import singleton_count as sc    # noqa: E402
import nbig2 as nb2             # noqa: E402

ns, Aarr, Iarr = cc.all_n(100000)
for n in map(int, sys.argv[1:]):
    A, I = int(Aarr[n - 4]), int(Iarr[n - 4])
    sd.CAP.clear()
    ec.construct(n)
    sqs = sd.CAP['sq']
    G = len(sqs)
    S = sc.singletons(A)[0] + 3
    rough_cells = sum(1 for x in range(A // 6 + 1, A + 1) if x % 2 and x % 3 and x % 5 and x % 7)
    out = []
    for t in (2, 8, 16, 32, 64, 128, 209):
        p = {}
        nb2.nbig2(A, t, S, p)
        U = p['small'] + p['bigd'] + p['last'] + (rough_cells + 3) // 4 + S // 2 + 2 + 30 + 35
        real = sum(1 for x, a, b in sqs if max(a, b) <= t)
        out.append(f"t={t}: LB {G - U} real {real}")
    print(n, 'G', G, ' | '.join(out), flush=True)
