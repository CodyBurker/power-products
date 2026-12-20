"""TESTED: the explicit window of EXACT.md (Corollary W) lies inside the exact feasible set F
(DP of region.feasible) for the frame heights H(N)."""
import sys
import numpy as np
import sim_exact as S
from region import feasible
S.BAL = True
for N in [int(x) for x in sys.argv[1:]]:
    H = S.frameH(N)
    F, Sc = feasible(H)
    cnt, p0, q0 = S.base(N)
    Zs, A, m = S.stats(cnt)
    lam, rho, up, dn = S.margins(cnt, p0, q0, H)
    flex = lam + rho
    U = min(up, dn)
    pts = set()
    for u in range(U + 1):
        for k in range(-u, u + 1):
            Z = Zs + 4 * k
            for W in range(A + 4 * u, A + flex - 2 * u + 1):
                if (W - Z) % 2: continue
                p, q = (W - Z) // 2, (W + Z) // 2
                pts.add((p, q))
    bad = sum(1 for p, q in pts if not (0 <= p < F.shape[0] and 0 <= q < F.shape[1] and F[p, q])); tot = len(pts)
    print("N=%d |F|=%d distinct window points=%d outside F=%d (flex=%d, U=%d)" % (N, F.sum(), tot, bad, flex, U))
